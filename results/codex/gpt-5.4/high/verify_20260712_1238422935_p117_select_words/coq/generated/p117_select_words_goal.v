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
Require Import SimpleC.EE.CAV.verify_20260712_1238422935_p117_select_words.p117_select_words_case.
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
  ((( &( "i" ) )) # Int  |->_)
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
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_rows)) <= i)) (PreH16 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition select_words_safety_wit_11 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_rows)) <= i)) (PreH17 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_12 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - start )) ”
.

Definition select_words_safety_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - start ) + 1 )) ”
.

Definition select_words_safety_wit_14 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_15 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need)) (PreH4 : (start >= 0)) (PreH5 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= need)) (PreH10 : (need < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= n)) (PreH18 : (out_size = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH20 : ((Zlength (output_rows)) <= i)) (PreH21 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_16 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (len = (i - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_17 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (len = (i - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_18 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (len = (i - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_19 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
).

Definition select_words_safety_wit_19_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_19_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_20 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_21 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_22 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_23 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_24 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_25 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_26 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_27 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_28 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_29 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH2 : (i < n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (out_size = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_rows)) <= i)) (PreH17 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_30 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_31 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= need)) (PreH12 : (need < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= n)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_rows)) <= i)) (PreH23 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_32 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start < 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= need)) (PreH12 : (need < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= n)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_rows)) <= i)) (PreH23 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_33 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= need)) (PreH12 : (need < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= n)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_rows)) <= i)) (PreH23 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_34 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH5 : (0 <= ((string_length (str_l)) + 1 ))) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= need)) (PreH12 : (need < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= n)) (PreH20 : (out_size = (Zlength (output_rows)))) (PreH21 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_rows)) <= i)) (PreH23 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_35 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_36 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_37 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_38 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ False ”
.

Definition select_words_safety_wit_39 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition select_words_safety_wit_40 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numc + 1 )) ”
).

Definition select_words_safety_wit_40_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((numc + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_40_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (numc + 1 )) ”
.

Definition select_words_safety_wit_41 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition select_words_safety_wit_41_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_41_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_42 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_43 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_44 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_45 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> (numc + 1 ))
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_46 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_47 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows)))) (PreH22 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH23 : ((Zlength (output_rows)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition select_words_safety_wit_48 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (n = (string_length (str_l)))) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= n)) (PreH13 : (out_size = (Zlength (output_rows)))) (PreH14 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH15 : ((Zlength (output_rows)) <= i)) (PreH16 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_49 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((n - start ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - start )) ”
.

Definition select_words_safety_wit_50 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
).

Definition select_words_safety_wit_50_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_50_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= ((n - start ) + 1 )) ”
.

Definition select_words_safety_wit_51 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_52 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need)) (PreH4 : (start >= 0)) (PreH5 : (i >= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= need)) (PreH9 : (need < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= n)) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_53 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (len = (n - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= n)) (PreH18 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ ((start + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + k )) ”
.

Definition select_words_safety_wit_54 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= n)) (PreH19 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition select_words_safety_wit_55 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (len = (n - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= n)) (PreH18 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_56 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
).

Definition select_words_safety_wit_56_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((out_size + 1 ) <= INT_MAX) ”
.

Definition select_words_safety_wit_56_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition select_words_safety_wit_57 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_58 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_59 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH19 : ((Zlength (output_rows)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows)) + 1 ) (app (output_ptrs) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition select_words_safety_wit_60 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition select_words_safety_wit_61 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition select_words_safety_wit_62 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> (-1))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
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
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= 0) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre output_rows ) ”
  &&  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (store_string s_pre str_l )
  **  (PtrArray.seg retval_3 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_rows)) (retval + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (need_pre: Z) (str_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = (string_length (str_l)))) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (0 <= need_pre)) (PreH6 : (need_pre < INT_MAX)) (PreH7 : (valid_string str_l )) (PreH8 : (all_ascii str_l )) (PreH9 : (valid_select_words_input_117 str_l )) (PreH10 : (((string_length (str_l)) + 2 ) < INT_MAX)) (PreH11 : (problem_117_pre_z str_l )) ,
  (PtrArray.undef_full retval_3 (retval + 1 ) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= need_pre) ” 
  &&  “ (need_pre < INT_MAX) ” 
  &&  “ (retval = (string_length (str_l))) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= 0) ” 
  &&  “ (select_scan_state_117 str_l 0 (-1) 0 need_pre output_rows ) ”
  &&  (PtrArray.seg retval_3 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg retval_3 (Zlength (output_rows)) (retval + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_2 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need)) (PreH4 : (start >= 0)) (PreH5 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH6 : (i < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= need)) (PreH10 : (need < INT_MAX)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (0 <= out_size)) (PreH17 : (out_size <= n)) (PreH18 : (out_size = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_rows_2)) <= i)) (PreH21 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ ((i - start ) = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 ((i - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH2 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (numc = need)) (PreH6 : (start >= 0)) (PreH7 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH8 : (i < n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= need)) (PreH12 : (need < INT_MAX)) (PreH13 : (n = (string_length (str_l)))) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (0 <= ch)) (PreH17 : (ch <= 127)) (PreH18 : (0 <= out_size)) (PreH19 : (out_size <= n)) (PreH20 : (out_size = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_rows_2)) <= i)) (PreH23 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval ((i - start ) + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_3 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (len = (i - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows_2 )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (len = (i - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows_2 )) (PreH20 : (w <> 0)) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_1 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows_2 )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (ch: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= n) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < i)) (PreH10 : (len = (i - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows_2 )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (ch: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= n) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_2 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need)) (PreH3 : (start >= 0)) (PreH4 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH5 : (i < n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= need)) (PreH9 : (need < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= n)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_3 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_rows_2)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) (-1) 0 need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_4 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i (0 + 1 ) need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_5 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 1)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = true)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start (numc + 1 ) need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_6 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start < 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) i 0 need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_4_7 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (retval = 0)) (PreH5 : ((is_consonant_z_117 ((Znth i (c_string (str_l)) 0))) = false)) (PreH6 : (0 <= ((string_length (str_l)) + 1 ))) (PreH7 : (start >= 0)) (PreH8 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need < INT_MAX)) (PreH14 : (n = (string_length (str_l)))) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (0 <= ch)) (PreH18 : (ch <= 127)) (PreH19 : (0 <= out_size)) (PreH20 : (out_size <= n)) (PreH21 : (out_size = (Zlength (output_rows_2)))) (PreH22 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH23 : ((Zlength (output_rows_2)) <= i)) (PreH24 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= (i + 1 )) ” 
  &&  “ (select_scan_state_117 str_l (i + 1 ) start numc need output_rows ) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_5 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (numc = need)) (PreH4 : (start >= 0)) (PreH5 : (i >= n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= need)) (PreH9 : (need < INT_MAX)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= ch)) (PreH14 : (ch <= 127)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= n)) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= i)) (PreH20 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ ((n - start ) = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (retval <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full retval 0 (sublist (start) ((start + 0 )) (str_l)) )
  **  (CharArray.undef_seg retval 0 ((n - start ) + 1 ) )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (retval: Z) (PreH1 : (ch <= INT_MAX)) (PreH2 : (ch >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (str_l)) + 1 ))) (PreH5 : (numc = need)) (PreH6 : (start >= 0)) (PreH7 : (i >= n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= need)) (PreH11 : (need < INT_MAX)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= ch)) (PreH16 : (ch <= 127)) (PreH17 : (0 <= out_size)) (PreH18 : (out_size <= n)) (PreH19 : (out_size = (Zlength (output_rows_2)))) (PreH20 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH21 : ((Zlength (output_rows_2)) <= i)) (PreH22 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((sublist (start) ((start + 0 )) (str_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (n - start )) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.undef_full retval ((n - start ) + 1 ) )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_6 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= n)) (PreH19 : (select_scan_state_117 str_l n start numc need output_rows_2 )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w (k + 1 ) (sublist (start) ((start + (k + 1 ) )) (str_l)) )
  **  (CharArray.undef_seg w (k + 1 ) (len + 1 ) )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k < len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= n)) (PreH19 : (select_scan_state_117 str_l n start numc need output_rows_2 )) (PreH20 : (w <> 0)) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ ((app ((sublist (start) ((start + k )) (str_l))) ((cons ((Znth (start + k ) (c_string (str_l)) 0)) ((@nil Z))))) = (sublist (start) ((start + (k + 1 ) )) (str_l))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
).

Definition select_words_entail_wit_7_1 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : (i >= n)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (n = (string_length (str_l)))) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= ch)) (PreH11 : (ch <= 127)) (PreH12 : (0 <= out_size)) (PreH13 : (out_size <= n)) (PreH14 : (out_size = (Zlength (output_rows_2)))) (PreH15 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_rows_2)) <= i)) (PreH17 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (numc = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (output_rows = (select_output_rows_117 (str_l) (need))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (start < 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_rows_2)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (start = (-1)) ” 
  &&  “ (numc = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need))))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength ((select_output_rows_117 (str_l) (need))))) ”
  &&  (PtrArray.seg data 0 (Zlength ((select_output_rows_117 (str_l) (need)))) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength ((select_output_rows_117 (str_l) (need)))) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need)) )
).

Definition select_words_entail_wit_7_2 := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc <> need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows_2)))) (PreH16 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_rows_2)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (output_rows = (select_output_rows_117 (str_l) (need))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (start: Z) (numc: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (numc <> need)) (PreH3 : (start >= 0)) (PreH4 : (i >= n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows_2)))) (PreH17 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_rows_2)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows_2 )) ,
  (PtrArray.seg data 0 (Zlength (output_rows_2)) output_ptrs_2 )
  **  (PtrArray.undef_seg data (Zlength (output_rows_2)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (n + 1 )) ” 
  &&  “ (out_size = (Zlength ((select_output_rows_117 (str_l) (need))))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength ((select_output_rows_117 (str_l) (need))))) ”
  &&  (PtrArray.seg data 0 (Zlength ((select_output_rows_117 (str_l) (need)))) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength ((select_output_rows_117 (str_l) (need)))) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need)) )
).

Definition select_words_entail_wit_7_3 := 
(
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows_2 )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (ch: Z) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ (output_rows = (select_output_rows_117 (str_l) (need))) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
) \/
(
forall (str_l: (@list Z)) (w: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length (str_l)) + 1 ))) (PreH3 : (k >= len)) (PreH4 : (0 <= k)) (PreH5 : (k <= len)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (0 <= start)) (PreH9 : (start < n)) (PreH10 : (len = (n - start ))) (PreH11 : (numc = need)) (PreH12 : (n = (string_length (str_l)))) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size < (n + 1 ))) (PreH17 : (out_size = (Zlength (output_rows_2)))) (PreH18 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH19 : ((Zlength (output_rows_2)) <= n)) (PreH20 : (select_scan_state_117 str_l n start numc need output_rows_2 )) (PreH21 : (w <> 0)) ,
  (PtrArray.seg data 0 ((Zlength (output_rows_2)) + 1 ) (app (output_ptrs_2) ((cons (w) ((@nil Z))))) )
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows_2)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (select_words_rows_heap_117 output_ptrs_2 output_rows_2 )
|--
  EX (output_ptrs: (@list Z))  (ch: Z) ,
  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (n + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((select_output_rows_117 (str_l) (need))))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength ((select_output_rows_117 (str_l) (need))))) ”
  &&  ((( &( "ch" ) )) # Int  |-> ch)
  **  (PtrArray.seg data 0 (Zlength ((select_output_rows_117 (str_l) (need)))) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength ((select_output_rows_117 (str_l) (need)))) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs (select_output_rows_117 (str_l) (need)) )
).

Definition select_words_return_wit_1 := 
(
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (need: Z) (n: Z) (out: Z) (data_2: Z) (start: Z) (numc: Z) (ch: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= need)) (PreH2 : (need < INT_MAX)) (PreH3 : (n = (string_length (str_l)))) (PreH4 : (out <> 0)) (PreH5 : (data_2 <> 0)) (PreH6 : (start = (-1))) (PreH7 : (numc = 0)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= out_size)) (PreH11 : (out_size <= (n + 1 ))) (PreH12 : (out_size = (Zlength (output_rows_2)))) (PreH13 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH14 : (output_rows_2 = (select_output_rows_117 (str_l) (need)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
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
forall (need_pre: Z) (s_pre: Z) (str_l: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (need: Z) (n: Z) (out: Z) (data_2: Z) (start: Z) (numc: Z) (ch: Z) (out_size: Z) (s: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (0 <= need)) (PreH3 : (need < INT_MAX)) (PreH4 : (n = (string_length (str_l)))) (PreH5 : (out <> 0)) (PreH6 : (data_2 <> 0)) (PreH7 : (start = (-1))) (PreH8 : (numc = 0)) (PreH9 : (0 <= ch)) (PreH10 : (ch <= 127)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= (n + 1 ))) (PreH13 : (out_size = (Zlength (output_rows_2)))) (PreH14 : ((Zlength (output_ptrs_2)) = (Zlength (output_rows_2)))) (PreH15 : (output_rows_2 = (select_output_rows_117 (str_l) (need)))) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows_2)) output_ptrs_2 )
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
  &&  (CharArray.full s_pre ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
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
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : ((i - start ) <= INT_MAX)) (PreH9 : (start >= INT_MIN)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (need >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : ((i - start ) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (numc = need)) (PreH19 : (start >= 0)) (PreH20 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH21 : (i < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (0 <= need)) (PreH25 : (need < INT_MAX)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= n)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH35 : ((Zlength (output_rows)) <= i)) (PreH36 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (((i - start ) + 1 ) < INT_MAX) ”
).

Definition select_words_partial_solve_wit_4_pure_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : ((i - start ) <= INT_MAX)) (PreH9 : (start >= INT_MIN)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (need >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : ((i - start ) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (numc = need)) (PreH19 : (start >= 0)) (PreH20 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH21 : (i < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (0 <= need)) (PreH25 : (need < INT_MAX)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= n)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH35 : ((Zlength (output_rows)) <= i)) (PreH36 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) > 0) ”
.

Definition select_words_partial_solve_wit_4_pure_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : ((i - start ) <= INT_MAX)) (PreH9 : (start >= INT_MIN)) (PreH10 : (numc >= INT_MIN)) (PreH11 : (out_size >= INT_MIN)) (PreH12 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH13 : (need >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : ((i - start ) >= INT_MIN)) (PreH17 : (0 <= ((string_length (str_l)) + 1 ))) (PreH18 : (numc = need)) (PreH19 : (start >= 0)) (PreH20 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH21 : (i < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= n)) (PreH24 : (0 <= need)) (PreH25 : (need < INT_MAX)) (PreH26 : (n = (string_length (str_l)))) (PreH27 : (out <> 0)) (PreH28 : (data <> 0)) (PreH29 : (0 <= ch)) (PreH30 : (ch <= 127)) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= n)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH35 : ((Zlength (output_rows)) <= i)) (PreH36 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (i - start ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_4_aux := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : ((Znth i (c_string (str_l)) 0) = 32)) (PreH4 : (i < n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= need)) (PreH8 : (need < INT_MAX)) (PreH9 : (n = (string_length (str_l)))) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (0 <= ch)) (PreH13 : (ch <= 127)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= n)) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((i - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((i - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need) ” 
  &&  “ (start >= 0) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_4 := select_words_partial_solve_wit_4_pure -> select_words_partial_solve_wit_4_aux.

Definition select_words_partial_solve_wit_5 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (len = (i - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_6 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < i)) (PreH8 : (len = (i - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_7 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (n: Z) (numc: Z) (i: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < i)) (PreH9 : (len = (i - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= i)) (PreH19 : (select_scan_state_117 str_l i start numc need output_rows )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < i) ” 
  &&  “ (len = (i - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_8_pure := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (need <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_size >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (need >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start < 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= need)) (PreH20 : (need < INT_MAX)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= n)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH30 : ((Zlength (output_rows)) <= i)) (PreH31 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_8_pure_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (need <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_size >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (need >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start < 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= need)) (PreH20 : (need < INT_MAX)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= n)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH30 : ((Zlength (output_rows)) <= i)) (PreH31 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_8_pure_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_size <= INT_MAX)) (PreH3 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH4 : (need <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_size >= INT_MIN)) (PreH9 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH10 : (need >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length (str_l)) + 1 ))) (PreH14 : (start < 0)) (PreH15 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= need)) (PreH20 : (need < INT_MAX)) (PreH21 : (n = (string_length (str_l)))) (PreH22 : (out <> 0)) (PreH23 : (data <> 0)) (PreH24 : (0 <= ch)) (PreH25 : (ch <= 127)) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= n)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH30 : ((Zlength (output_rows)) <= i)) (PreH31 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> 0)
  **  ((( &( "start" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_8_aux := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start < 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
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
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_8 := select_words_partial_solve_wit_8_pure -> select_words_partial_solve_wit_8_aux.

Definition select_words_partial_solve_wit_9_pure := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ” 
  &&  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (start >= 0)) (PreH17 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH18 : (i < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ” 
  &&  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
).

Definition select_words_partial_solve_wit_9_pure_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (start >= 0)) (PreH17 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH18 : (i < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (Znth i (c_string (str_l)) 0)) ”
.

Definition select_words_partial_solve_wit_9_pure_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : ((Znth i (c_string (str_l)) 0) <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : ((Znth i (c_string (str_l)) 0) >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (start >= 0)) (PreH17 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH18 : (i < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "addc" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> (Znth i (c_string (str_l)) 0))
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ ((Znth i (c_string (str_l)) 0) <= 127) ”
.

Definition select_words_partial_solve_wit_9_aux := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start >= 0)) (PreH2 : ((Znth i (c_string (str_l)) 0) <> 32)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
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
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_9 := select_words_partial_solve_wit_9_pure -> select_words_partial_solve_wit_9_aux.

Definition select_words_partial_solve_wit_10_pure := 
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ”
) \/
(
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (ch <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((n - start ) <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (ch >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : ((n - start ) >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (numc = need)) (PreH17 : (start >= 0)) (PreH18 : (i >= n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (((n - start ) + 1 ) < INT_MAX) ”
).

Definition select_words_partial_solve_wit_10_pure_split_goal_1 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (ch <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((n - start ) <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (ch >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : ((n - start ) >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (numc = need)) (PreH17 : (start >= 0)) (PreH18 : (i >= n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) > 0) ”
.

Definition select_words_partial_solve_wit_10_pure_split_goal_2 := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (start <= INT_MAX)) (PreH2 : (numc <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (ch <= INT_MAX)) (PreH5 : (need <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((n - start ) <= INT_MAX)) (PreH8 : (start >= INT_MIN)) (PreH9 : (numc >= INT_MIN)) (PreH10 : (out_size >= INT_MIN)) (PreH11 : (ch >= INT_MIN)) (PreH12 : (need >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : ((n - start ) >= INT_MIN)) (PreH15 : (0 <= ((string_length (str_l)) + 1 ))) (PreH16 : (numc = need)) (PreH17 : (start >= 0)) (PreH18 : (i >= n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= need)) (PreH22 : (need < INT_MAX)) (PreH23 : (n = (string_length (str_l)))) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (0 <= ch)) (PreH27 : (ch <= 127)) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= n)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH32 : ((Zlength (output_rows)) <= i)) (PreH33 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> (n - start ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "need" ) )) # Int  |-> need)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "numc" ) )) # Int  |-> numc)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ”
.

Definition select_words_partial_solve_wit_10_aux := 
forall (str_l: (@list Z)) (s: Z) (start: Z) (numc: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (ch: Z) (data: Z) (out: Z) (need: Z) (n: Z) (i: Z) (PreH1 : (numc = need)) (PreH2 : (start >= 0)) (PreH3 : (i >= n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= need)) (PreH7 : (need < INT_MAX)) (PreH8 : (n = (string_length (str_l)))) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (0 <= ch)) (PreH12 : (ch <= 127)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= n)) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= i)) (PreH18 : (select_scan_state_117 str_l i start numc need output_rows )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (((n - start ) + 1 ) < INT_MAX) ” 
  &&  “ (((n - start ) + 1 ) > 0) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (numc = need) ” 
  &&  “ (start >= 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= i) ” 
  &&  “ (select_scan_state_117 str_l i start numc need output_rows ) ”
  &&  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
.

Definition select_words_partial_solve_wit_10 := select_words_partial_solve_wit_10_pure -> select_words_partial_solve_wit_10_aux.

Definition select_words_partial_solve_wit_11 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k < len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (len = (n - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= n)) (PreH18 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k < len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w k k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_12 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (k >= len)) (PreH2 : (0 <= k)) (PreH3 : (k <= len)) (PreH4 : (0 <= need)) (PreH5 : (need < INT_MAX)) (PreH6 : (0 <= start)) (PreH7 : (start < n)) (PreH8 : (len = (n - start ))) (PreH9 : (numc = need)) (PreH10 : (n = (string_length (str_l)))) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < (n + 1 ))) (PreH15 : (out_size = (Zlength (output_rows)))) (PreH16 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_rows)) <= n)) (PreH18 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH19 : (w <> 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (store_string s str_l )
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
  **  (CharArray.undef_seg w k (len + 1 ) )
|--
  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((w + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  (CharArray.undef_missing_i w len k (len + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
  **  (CharArray.full w k (sublist (start) ((start + k )) (str_l)) )
.

Definition select_words_partial_solve_wit_13 := 
forall (str_l: (@list Z)) (s: Z) (w: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (data: Z) (out: Z) (numc: Z) (n: Z) (start: Z) (need: Z) (len: Z) (k: Z) (PreH1 : (0 <= ((string_length (str_l)) + 1 ))) (PreH2 : (k >= len)) (PreH3 : (0 <= k)) (PreH4 : (k <= len)) (PreH5 : (0 <= need)) (PreH6 : (need < INT_MAX)) (PreH7 : (0 <= start)) (PreH8 : (start < n)) (PreH9 : (len = (n - start ))) (PreH10 : (numc = need)) (PreH11 : (n = (string_length (str_l)))) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size < (n + 1 ))) (PreH16 : (out_size = (Zlength (output_rows)))) (PreH17 : ((Zlength (output_ptrs)) = (Zlength (output_rows)))) (PreH18 : ((Zlength (output_rows)) <= n)) (PreH19 : (select_scan_state_117 str_l n start numc need output_rows )) (PreH20 : (w <> 0)) ,
  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg w (len + 1 ) (len + 1 ) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.seg data 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data (Zlength (output_rows)) (n + 1 ) )
  **  (select_words_rows_heap_117 output_ptrs output_rows )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length (str_l)) + 1 )) ” 
  &&  “ (k >= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= need) ” 
  &&  “ (need < INT_MAX) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (len = (n - start )) ” 
  &&  “ (numc = need) ” 
  &&  “ (n = (string_length (str_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < (n + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_ptrs)) = (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= n) ” 
  &&  “ (select_scan_state_117 str_l n start numc need output_rows ) ” 
  &&  “ (w <> 0) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_missing_i data out_size (Zlength (output_rows)) (n + 1 ) )
  **  (CharArray.full w (k + 1 ) (app ((sublist (start) ((start + k )) (str_l))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str_l)) + 1 ) (c_string (str_l)) )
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
Axiom proof_of_select_words_entail_wit_1 : select_words_entail_wit_1.
Axiom proof_of_select_words_entail_wit_2 : select_words_entail_wit_2.
Axiom proof_of_select_words_entail_wit_3 : select_words_entail_wit_3.
Axiom proof_of_select_words_entail_wit_4_1 : select_words_entail_wit_4_1.
Axiom proof_of_select_words_entail_wit_4_2 : select_words_entail_wit_4_2.
Axiom proof_of_select_words_entail_wit_4_3 : select_words_entail_wit_4_3.
Axiom proof_of_select_words_entail_wit_4_4 : select_words_entail_wit_4_4.
Axiom proof_of_select_words_entail_wit_4_5 : select_words_entail_wit_4_5.
Axiom proof_of_select_words_entail_wit_4_6 : select_words_entail_wit_4_6.
Axiom proof_of_select_words_entail_wit_4_7 : select_words_entail_wit_4_7.
Axiom proof_of_select_words_entail_wit_5 : select_words_entail_wit_5.
Axiom proof_of_select_words_entail_wit_6 : select_words_entail_wit_6.
Axiom proof_of_select_words_entail_wit_7_1 : select_words_entail_wit_7_1.
Axiom proof_of_select_words_entail_wit_7_2 : select_words_entail_wit_7_2.
Axiom proof_of_select_words_entail_wit_7_3 : select_words_entail_wit_7_3.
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
