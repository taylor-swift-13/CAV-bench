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
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (i + 1 ))) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH13 : (start = (-1))) (PreH14 : (numc = 0)) (PreH15 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition select_words_safety_wit_14 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (i + 1 ))) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH16 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition select_words_safety_wit_15 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (start = (-1))) (PreH15 : (numc = 0)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_16 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH17 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_17 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_18 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_19 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition select_words_safety_wit_20 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (((i - start ) + 1 ) < INT_MAX)) (PreH2 : (((i - start ) + 1 ) > 0)) (PreH3 : (start <= INT_MAX)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH11 : (start >= INT_MIN)) (PreH12 : (numc >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (addc_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (0 <= n)) (PreH28 : ((n + 1 ) < INT_MAX)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= (i + 1 ))) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH35 : (0 <= start)) (PreH36 : (start < i)) (PreH37 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH38 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition select_words_safety_wit_21 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (((i - start ) + 1 ) < INT_MAX)) (PreH2 : (((i - start ) + 1 ) > 0)) (PreH3 : (start <= INT_MAX)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH11 : (start >= INT_MIN)) (PreH12 : (numc >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (addc_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (0 <= n)) (PreH28 : ((n + 1 ) < INT_MAX)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= (i + 1 ))) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH35 : (0 <= start)) (PreH36 : (start < i)) (PreH37 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH38 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_22 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (((i - start ) + 1 ) > 0)) (PreH4 : (start <= INT_MAX)) (PreH5 : (numc <= INT_MAX)) (PreH6 : (out_size <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc_v <= INT_MAX)) (PreH11 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH12 : (start >= INT_MIN)) (PreH13 : (numc >= INT_MIN)) (PreH14 : (out_size >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (need_pre >= INT_MIN)) (PreH18 : (addc_v >= INT_MIN)) (PreH19 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH20 : (0 <= ((string_length (str_l)) + 1 ))) (PreH21 : (numc = need_pre)) (PreH22 : (start >= 0)) (PreH23 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH24 : (i < n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (n = (string_length (str_l)))) (PreH28 : (0 <= n)) (PreH29 : ((n + 1 ) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= (i + 1 ))) (PreH34 : (out_size = (Zlength (output_rows)))) (PreH35 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH36 : (0 <= start)) (PreH37 : (start < i)) (PreH38 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH39 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_23 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (k < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= i)) (PreH7 : (len = (i - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_24 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_25 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (k >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= i)) (PreH7 : (len = (i - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_26 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
).

Definition select_words_safety_wit_26_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_26_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_27 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_28 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_29 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_30 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_31 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_32 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_33 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_34 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_35 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_36 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (start = (-1))) (PreH15 : (numc = 0)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_37 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH17 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_38 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_39 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_40 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_41 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= (i + 1 ))) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH20 : (start = (-1))) (PreH21 : (numc = 0)) (PreH22 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_42 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= (i + 1 ))) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH20 : (start = (-1))) (PreH21 : (numc = 0)) (PreH22 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_43 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= (i + 1 ))) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH20 : (0 <= start)) (PreH21 : (start < i)) (PreH22 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH23 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_44 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= (i + 1 ))) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH20 : (0 <= start)) (PreH21 : (start < i)) (PreH22 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH23 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_45 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_46 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_47 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_48 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_49 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition select_words_safety_wit_50 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
).

Definition select_words_safety_wit_50_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_50_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (numc + 1 )) ”
.

Definition select_words_safety_wit_51 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition select_words_safety_wit_51_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_51_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_52 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_53 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_54 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_55 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> (numc + 1 ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_56 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_57 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (len_v: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_58 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (i + 1 ))) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH13 : (start = (-1))) (PreH14 : (numc = 0)) (PreH15 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_59 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= n)) (PreH6 : ((n + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= out_size)) (PreH10 : (out_size <= (i + 1 ))) (PreH11 : (out_size = (Zlength (output_rows)))) (PreH12 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH13 : (0 <= start)) (PreH14 : (start < i)) (PreH15 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH16 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_60 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (start >= 0)) (PreH2 : (i >= n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (start = (-1))) (PreH15 : (numc = 0)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_61 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH14 : (0 <= start)) (PreH15 : (start < i)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH17 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_62 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition select_words_safety_wit_63 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : ((len + 1 ) < INT_MAX)) (PreH2 : ((len + 1 ) > 0)) (PreH3 : (numc <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (need_pre <= INT_MAX)) (PreH8 : (addc_v <= INT_MAX)) (PreH9 : (ch_v <= INT_MAX)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= start)) (PreH22 : (start < n)) (PreH23 : (len = (n - start ))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= (n + 1 ))) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition select_words_safety_wit_64 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : ((len + 1 ) < INT_MAX)) (PreH2 : ((len + 1 ) > 0)) (PreH3 : (numc <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (need_pre <= INT_MAX)) (PreH8 : (addc_v <= INT_MAX)) (PreH9 : (ch_v <= INT_MAX)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= start)) (PreH22 : (start < n)) (PreH23 : (len = (n - start ))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= (n + 1 ))) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_65 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((len + 1 ) < INT_MAX)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval (len + 1 ) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_66 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (k < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (len = (n - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_67 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_68 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (k >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (len = (n - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_69 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
).

Definition select_words_safety_wit_69_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((out_size + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_69_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_70 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_71 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_72 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (ch_v: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  ((( &( "w" ) )) # Ptr  |-> w)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_73 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_74 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_75 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (ch_v: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_entail_wit_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 + 1 )) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre output_rows ) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((select_current_117 (str_l) (0) (need_pre)) = (@nil Z)) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_rows)) (retval + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (0 + 1 )) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre output_rows ) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ ((select_current_117 (str_l) (0) (need_pre)) = (word_payload_117 (str_l) ((-1)) (0))) ” 
  &&  “ (0 = (count_consonants_z_117 ((word_payload_117 (str_l) ((-1)) (0))))) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_rows)) (retval + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_2 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i))) ” 
  &&  “ (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i))))) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : ((i - start ) <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : ((i - start ) >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (numc = need_pre)) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_2_split_goal_spatial := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : ((i - start ) <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : ((i - start ) >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (numc = need_pre)) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_entail_wit_3 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (((i - start ) + 1 ) > 0)) (PreH2 : (start <= INT_MAX)) (PreH3 : (numc <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (need_pre <= INT_MAX)) (PreH8 : (addc_v <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (numc = need_pre)) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i))) ” 
  &&  “ (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i))))) ”
  &&  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_entail_wit_4 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (((i - start ) + 1 ) > 0)) (PreH4 : (start <= INT_MAX)) (PreH5 : (numc <= INT_MAX)) (PreH6 : (out_size <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc_v <= INT_MAX)) (PreH11 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH12 : (start >= INT_MIN)) (PreH13 : (numc >= INT_MIN)) (PreH14 : (out_size >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (need_pre >= INT_MIN)) (PreH18 : (addc_v >= INT_MIN)) (PreH19 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH20 : (0 <= ((string_length (str_l)) + 1 ))) (PreH21 : (numc = need_pre)) (PreH22 : (start >= 0)) (PreH23 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH24 : (i < n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (n = (string_length (str_l)))) (PreH28 : (0 <= n)) (PreH29 : ((n + 1 ) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= (i + 1 ))) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH36 : (0 <= start)) (PreH37 : (start < i)) (PreH38 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH39 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg retval 0 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (((i - start ) + 1 ) < INT_MAX)) (PreH3 : (((i - start ) + 1 ) > 0)) (PreH4 : (start <= INT_MAX)) (PreH5 : (numc <= INT_MAX)) (PreH6 : (out_size <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (need_pre <= INT_MAX)) (PreH10 : (addc_v <= INT_MAX)) (PreH11 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH12 : (start >= INT_MIN)) (PreH13 : (numc >= INT_MIN)) (PreH14 : (out_size >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (need_pre >= INT_MIN)) (PreH18 : (addc_v >= INT_MIN)) (PreH19 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH20 : (0 <= ((string_length (str_l)) + 1 ))) (PreH21 : (numc = need_pre)) (PreH22 : (start >= 0)) (PreH23 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH24 : (i < n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (n = (string_length (str_l)))) (PreH28 : (0 <= n)) (PreH29 : ((n + 1 ) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i <= n)) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= (i + 1 ))) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH36 : (0 <= start)) (PreH37 : (start < i)) (PreH38 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH39 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_5 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_6_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) ,
  (PtrArray.seg data 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= ((i + 1 ) + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= ((i + 1 ) + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) ((-1)) ((i + 1 )))) ” 
  &&  “ (0 = (count_consonants_z_117 ((word_payload_117 (str_l) ((-1)) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) ((-1)) ((i + 1 )))) ” 
  &&  “ (0 = (count_consonants_z_117 ((word_payload_117 (str_l) ((-1)) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_3 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need_pre output_rows ) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) ((-1)) ((i + 1 )))) ” 
  &&  “ (0 = (count_consonants_z_117 ((word_payload_117 (str_l) ((-1)) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_4 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need_pre output_rows ) ” 
  &&  “ (i = (-1)) ” 
  &&  “ ((0 + 1 ) = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need_pre output_rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) (i) ((i + 1 )))) ” 
  &&  “ ((0 + 1 ) = (count_consonants_z_117 ((word_payload_117 (str_l) (i) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_5 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need_pre output_rows ) ” 
  &&  “ (start = (-1)) ” 
  &&  “ ((numc + 1 ) = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) (start) ((i + 1 )))) ” 
  &&  “ ((numc + 1 ) = (count_consonants_z_117 ((word_payload_117 (str_l) (start) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_6 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH21 : (start = (-1))) (PreH22 : (numc = 0)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need_pre output_rows ) ” 
  &&  “ (i = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need_pre output_rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) (i) ((i + 1 )))) ” 
  &&  “ (0 = (count_consonants_z_117 ((word_payload_117 (str_l) (i) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_6_7 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (0 <= n)) (PreH14 : ((n + 1 ) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= (i + 1 ))) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH21 : (0 <= start)) (PreH22 : (start < i)) (PreH23 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH24 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre output_rows ) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (numc = 0) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (@nil Z)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
  ||
  (EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= ((i + 1 ) + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < (i + 1 )) ” 
  &&  “ ((select_current_117 (str_l) ((i + 1 )) (need_pre)) = (word_payload_117 (str_l) (start) ((i + 1 )))) ” 
  &&  “ (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) ((i + 1 )))))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows ))
.

Definition select_words_entail_wit_7 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (numc = need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc = need_pre)) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_8 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (0 <= start)) (PreH5 : (start < n)) (PreH6 : (len = (n - start ))) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= (n + 1 ))) (PreH9 : (out_size = (Zlength (output_rows)))) (PreH10 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ (ch_v <= INT_MAX) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ (ch_v >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (numc <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (start <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (ch_v <= INT_MAX)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (0 <= start)) (PreH21 : (start < n)) (PreH22 : (len = (n - start ))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= (n + 1 ))) (PreH25 : (out_size = (Zlength (output_rows)))) (PreH26 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_8_split_goal_spatial := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (numc <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (start <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (ch_v <= INT_MAX)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (0 <= start)) (PreH21 : (start < n)) (PreH22 : (len = (n - start ))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= (n + 1 ))) (PreH25 : (out_size = (Zlength (output_rows)))) (PreH26 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_entail_wit_9 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : ((len + 1 ) > 0)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (start <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (ch_v <= INT_MAX)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (start >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (need_pre >= INT_MIN)) (PreH14 : (addc_v >= INT_MIN)) (PreH15 : (ch_v >= INT_MIN)) (PreH16 : (0 <= ((string_length (str_l)) + 1 ))) (PreH17 : (out <> 0)) (PreH18 : (data <> 0)) (PreH19 : (n = (string_length (str_l)))) (PreH20 : (0 <= start)) (PreH21 : (start < n)) (PreH22 : (len = (n - start ))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= (n + 1 ))) (PreH25 : (out_size = (Zlength (output_rows)))) (PreH26 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ (ch_v <= INT_MAX) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ (ch_v >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) < INT_MAX) ”
  &&  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_9_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) < INT_MAX) ”
.

Definition select_words_entail_wit_9_split_goal_spatial := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_entail_wit_10 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (ch_v: Z) (addc_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((len + 1 ) < INT_MAX)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg retval 0 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (ch_v: Z) (addc_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((len + 1 ) < INT_MAX)) (PreH3 : ((len + 1 ) > 0)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : (ch_v <= INT_MAX)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (ch_v >= INT_MIN)) (PreH18 : (0 <= ((string_length (str_l)) + 1 ))) (PreH19 : (out <> 0)) (PreH20 : (data <> 0)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (0 <= start)) (PreH23 : (start < n)) (PreH24 : (len = (n - start ))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= (n + 1 ))) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_11 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_return_wit_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data_2 <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (PtrArray.seg data_2 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data_2 out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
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
forall (need_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data_2 <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows_2 )) ,
  (PtrArray.seg data_2 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data_2 out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength (output_rows)) <= ((string_length (str_l)) + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (problem_117_spec_z str_l need_pre output_rows ) ”
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) ((string_length (str_l)) + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_return_wit_2 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (numc <> need_pre)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data_2 <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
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
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need_pre)) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (out <> 0)) (PreH6 : (data_2 <> 0)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= (i + 1 ))) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH16 : (0 <= start)) (PreH17 : (start < i)) (PreH18 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH19 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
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

Definition select_words_return_wit_3 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (out <> 0)) (PreH4 : (data_2 <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= n)) (PreH7 : ((n + 1 ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (i + 1 ))) (PreH12 : (out_size = (Zlength (output_rows_2)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH14 : (start = (-1))) (PreH15 : (numc = 0)) (PreH16 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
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
forall (need_pre: Z) (str_l: (@list Z)) (output_ptrs_2: (@list Z)) (start: Z) (numc: Z) (output_rows_2: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (out <> 0)) (PreH5 : (data_2 <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows_2 )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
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
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (PreH1 : (((i - start ) + 1 ) < INT_MAX)) (PreH2 : (((i - start ) + 1 ) > 0)) (PreH3 : (start <= INT_MAX)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH11 : (start >= INT_MIN)) (PreH12 : (numc >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (addc_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (0 <= n)) (PreH28 : ((n + 1 ) < INT_MAX)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= (i + 1 ))) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH35 : (0 <= start)) (PreH36 : (start < i)) (PreH37 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH38 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_4_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (addc_v: Z) (PreH1 : (((i - start ) + 1 ) < INT_MAX)) (PreH2 : (((i - start ) + 1 ) > 0)) (PreH3 : (start <= INT_MAX)) (PreH4 : (numc <= INT_MAX)) (PreH5 : (out_size <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (need_pre <= INT_MAX)) (PreH9 : (addc_v <= INT_MAX)) (PreH10 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH11 : (start >= INT_MIN)) (PreH12 : (numc >= INT_MIN)) (PreH13 : (out_size >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (need_pre >= INT_MIN)) (PreH17 : (addc_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (numc = need_pre)) (PreH21 : (start >= 0)) (PreH22 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH23 : (i < n)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (0 <= n)) (PreH28 : ((n + 1 ) < INT_MAX)) (PreH29 : (0 <= i)) (PreH30 : (i <= n)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= (i + 1 ))) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH35 : (0 <= start)) (PreH36 : (start < i)) (PreH37 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH38 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (i <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= INT_MAX) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (i >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need_pre) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i))) ” 
  &&  “ (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i))))) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_4 := select_words_partial_solve_wit_4_pure -> select_words_partial_solve_wit_4_aux.

Definition select_words_partial_solve_wit_5 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (k < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= i)) (PreH7 : (len = (i - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_6 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (k >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= i)) (PreH7 : (len = (i - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_7 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (i: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= i)) (PreH8 : (len = (i - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_8_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (need_pre <= INT_MAX)) (PreH6 : (addc_v <= INT_MAX)) (PreH7 : (len_v <= INT_MAX)) (PreH8 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH9 : (0 >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (need_pre >= INT_MIN)) (PreH14 : (addc_v >= INT_MIN)) (PreH15 : (len_v >= INT_MIN)) (PreH16 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (0 <= n)) (PreH25 : ((n + 1 ) < INT_MAX)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= (i + 1 ))) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH32 : (start = (-1))) (PreH33 : (numc = 0)) (PreH34 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_8_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (need_pre <= INT_MAX)) (PreH6 : (addc_v <= INT_MAX)) (PreH7 : (len_v <= INT_MAX)) (PreH8 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH9 : (0 >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (need_pre >= INT_MIN)) (PreH14 : (addc_v >= INT_MIN)) (PreH15 : (len_v >= INT_MIN)) (PreH16 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (0 <= n)) (PreH25 : ((n + 1 ) < INT_MAX)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= (i + 1 ))) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH32 : (start = (-1))) (PreH33 : (numc = 0)) (PreH34 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_8_pure_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (need_pre <= INT_MAX)) (PreH6 : (addc_v <= INT_MAX)) (PreH7 : (len_v <= INT_MAX)) (PreH8 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH9 : (0 >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (need_pre >= INT_MIN)) (PreH14 : (addc_v >= INT_MIN)) (PreH15 : (len_v >= INT_MIN)) (PreH16 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (start < 0)) (PreH19 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH20 : (i < n)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (0 <= n)) (PreH25 : ((n + 1 ) < INT_MAX)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= (i + 1 ))) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH32 : (start = (-1))) (PreH33 : (numc = 0)) (PreH34 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_8_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (start = (-1))) (PreH16 : (numc = 0)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start < 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (numc = 0) ” 
  &&  “ ((select_current_117 (str_l) (i) (need_pre)) = (@nil Z)) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_8 := select_words_partial_solve_wit_8_pure -> select_words_partial_solve_wit_8_aux.

Definition select_words_partial_solve_wit_9_pure := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (len_v <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (len_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_9_pure_split_goal_1 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (len_v <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (len_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_9_pure_split_goal_2 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (w_v: Z) (addc_v: Z) (len_v: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (need_pre <= INT_MAX)) (PreH7 : (addc_v <= INT_MAX)) (PreH8 : (len_v <= INT_MAX)) (PreH9 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH10 : (start >= INT_MIN)) (PreH11 : (numc >= INT_MIN)) (PreH12 : (out_size >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (need_pre >= INT_MIN)) (PreH16 : (addc_v >= INT_MIN)) (PreH17 : (len_v >= INT_MIN)) (PreH18 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH19 : (0 <= ((string_length (str_l)) + 1 ))) (PreH20 : (start >= 0)) (PreH21 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH22 : (i < n)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (n = (string_length (str_l)))) (PreH26 : (0 <= n)) (PreH27 : ((n + 1 ) < INT_MAX)) (PreH28 : (0 <= i)) (PreH29 : (i <= n)) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= (i + 1 ))) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH34 : (0 <= start)) (PreH35 : (start < i)) (PreH36 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH37 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_9_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_ptrs: (@list Z)) (start: Z) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (i + 1 ))) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l i start numc need_pre output_rows )) (PreH15 : (0 <= start)) (PreH16 : (start < i)) (PreH17 : ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i)))) (PreH18 : (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i)))))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l i start numc need_pre output_rows ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((select_current_117 (str_l) (i) (need_pre)) = (word_payload_117 (str_l) (start) (i))) ” 
  &&  “ (numc = (count_consonants_z_117 ((word_payload_117 (str_l) (start) (i))))) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_9 := select_words_partial_solve_wit_9_pure -> select_words_partial_solve_wit_9_aux.

Definition select_words_partial_solve_wit_10_pure := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (w_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : ((len + 1 ) < INT_MAX)) (PreH2 : ((len + 1 ) > 0)) (PreH3 : (numc <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (need_pre <= INT_MAX)) (PreH8 : (addc_v <= INT_MAX)) (PreH9 : (ch_v <= INT_MAX)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= start)) (PreH22 : (start < n)) (PreH23 : (len = (n - start ))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= (n + 1 ))) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "addc" ) )) # Int  |-> addc_v)
  **  ((( &( "w" ) )) # Ptr  |-> w_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "need" ) )) # Int  |-> need_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_10_aux := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (addc_v: Z) (out: Z) (data: Z) (n: Z) (start: Z) (len: Z) (out_size: Z) (numc: Z) (PreH1 : ((len + 1 ) < INT_MAX)) (PreH2 : ((len + 1 ) > 0)) (PreH3 : (numc <= INT_MAX)) (PreH4 : (out_size <= INT_MAX)) (PreH5 : (start <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (need_pre <= INT_MAX)) (PreH8 : (addc_v <= INT_MAX)) (PreH9 : (ch_v <= INT_MAX)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : (start >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (need_pre >= INT_MIN)) (PreH15 : (addc_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (out <> 0)) (PreH19 : (data <> 0)) (PreH20 : (n = (string_length (str_l)))) (PreH21 : (0 <= start)) (PreH22 : (start < n)) (PreH23 : (len = (n - start ))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= (n + 1 ))) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((len + 1 ) > 0) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((len + 1 ) > 0) ” 
  &&  “ (numc <= INT_MAX) ” 
  &&  “ (out_size <= INT_MAX) ” 
  &&  “ (start <= INT_MAX) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (need_pre <= INT_MAX) ” 
  &&  “ (addc_v <= INT_MAX) ” 
  &&  “ (ch_v <= INT_MAX) ” 
  &&  “ (numc >= INT_MIN) ” 
  &&  “ (out_size >= INT_MIN) ” 
  &&  “ (start >= INT_MIN) ” 
  &&  “ (n >= INT_MIN) ” 
  &&  “ (need_pre >= INT_MIN) ” 
  &&  “ (addc_v >= INT_MIN) ” 
  &&  “ (ch_v >= INT_MIN) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_10 := select_words_partial_solve_wit_10_pure -> select_words_partial_solve_wit_10_aux.

Definition select_words_partial_solve_wit_11 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (k < len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (len = (n - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_12 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (k >= len)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (0 <= start)) (PreH6 : (start <= n)) (PreH7 : (len = (n - start ))) (PreH8 : (0 <= k)) (PreH9 : (k <= len)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= n)) (PreH12 : (out_size = (Zlength (output_rows)))) (PreH13 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.seg w 0 k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_13 := 
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (w: Z) (output_ptrs: (@list Z)) (numc: Z) (output_rows: (@list (@list Z))) (out_size: Z) (k: Z) (len: Z) (start: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = (string_length (str_l)))) (PreH6 : (0 <= start)) (PreH7 : (start <= n)) (PreH8 : (len = (n - start ))) (PreH9 : (0 <= k)) (PreH10 : (k <= len)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : (select_scan_state_117 str_l n start numc need_pre output_rows )) ,
  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (select_scan_state_117 str_l n start numc need_pre output_rows ) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.seg w 0 (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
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
Axiom proof_of_select_words_safety_wit_63 : select_words_safety_wit_63.
Axiom proof_of_select_words_safety_wit_64 : select_words_safety_wit_64.
Axiom proof_of_select_words_safety_wit_65 : select_words_safety_wit_65.
Axiom proof_of_select_words_safety_wit_66 : select_words_safety_wit_66.
Axiom proof_of_select_words_safety_wit_67 : select_words_safety_wit_67.
Axiom proof_of_select_words_safety_wit_68 : select_words_safety_wit_68.
Axiom proof_of_select_words_safety_wit_69 : select_words_safety_wit_69.
Axiom proof_of_select_words_safety_wit_70 : select_words_safety_wit_70.
Axiom proof_of_select_words_safety_wit_71 : select_words_safety_wit_71.
Axiom proof_of_select_words_safety_wit_72 : select_words_safety_wit_72.
Axiom proof_of_select_words_safety_wit_73 : select_words_safety_wit_73.
Axiom proof_of_select_words_safety_wit_74 : select_words_safety_wit_74.
Axiom proof_of_select_words_safety_wit_75 : select_words_safety_wit_75.
Axiom proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Axiom proof_of_select_words_entail_wit_2 : select_words_entail_wit_2.
Axiom proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Axiom proof_of_select_words_entail_wit_4 : select_words_entail_wit_4.
Axiom proof_of_select_words_entail_wit_5 : select_words_entail_wit_5.
Axiom proof_of_select_words_entail_wit_6_1 : select_words_entail_wit_6_1.
Axiom proof_of_select_words_entail_wit_6_2 : select_words_entail_wit_6_2.
Axiom proof_of_select_words_entail_wit_6_3 : select_words_entail_wit_6_3.
Axiom proof_of_select_words_entail_wit_6_4 : select_words_entail_wit_6_4.
Axiom proof_of_select_words_entail_wit_6_5 : select_words_entail_wit_6_5.
Axiom proof_of_select_words_entail_wit_6_6 : select_words_entail_wit_6_6.
Axiom proof_of_select_words_entail_wit_6_7 : select_words_entail_wit_6_7.
Axiom proof_of_select_words_entail_wit_7 : select_words_entail_wit_7.
Axiom proof_of_select_words_entail_wit_8 : select_words_entail_wit_8.
Axiom proof_of_select_words_entail_wit_9 : select_words_entail_wit_9.
Axiom proof_of_select_words_entail_wit_10 : select_words_entail_wit_10.
Axiom proof_of_select_words_entail_wit_11 : select_words_entail_wit_11.
Axiom proof_of_select_words_return_wit_1 : select_words_return_wit_1.
Axiom proof_of_select_words_return_wit_2 : select_words_return_wit_2.
Axiom proof_of_select_words_return_wit_3 : select_words_return_wit_3.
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
