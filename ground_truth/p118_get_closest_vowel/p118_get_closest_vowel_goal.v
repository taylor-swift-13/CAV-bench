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
Require Import p118_get_closest_vowel.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function is_vowel_code -----*)

Definition is_vowel_code_safety_wit_1 := 
forall (ch_pre: Z) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition is_vowel_code_safety_wit_2 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_3 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition is_vowel_code_safety_wit_4 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_5 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 69)) (PreH2 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition is_vowel_code_safety_wit_6 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_7 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition is_vowel_code_safety_wit_8 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_9 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition is_vowel_code_safety_wit_10 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_11 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition is_vowel_code_safety_wit_12 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_13 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition is_vowel_code_safety_wit_14 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_15 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition is_vowel_code_safety_wit_16 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_17 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition is_vowel_code_safety_wit_18 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_19 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition is_vowel_code_safety_wit_20 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_vowel_code_safety_wit_21 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  ((( &( "ch" ) )) # Int  |-> ch_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_vowel_code_return_wit_1 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (0 = 0) ” 
  &&  “ ~((is_vowel ch_pre )) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ ~((is_vowel ch_pre )) ”
  &&  emp
).

Definition is_vowel_code_return_wit_1_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre <> 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  ~((is_vowel ch_pre ))
.

Definition is_vowel_code_return_wit_2 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 117 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_2_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 117)) (PreH2 : (ch_pre <> 111)) (PreH3 : (ch_pre <> 105)) (PreH4 : (ch_pre <> 101)) (PreH5 : (ch_pre <> 97)) (PreH6 : (ch_pre <> 85)) (PreH7 : (ch_pre <> 79)) (PreH8 : (ch_pre <> 73)) (PreH9 : (ch_pre <> 69)) (PreH10 : (ch_pre <> 65)) ,
  (is_vowel 117 )
.

Definition is_vowel_code_return_wit_3 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 111 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_3_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 111)) (PreH2 : (ch_pre <> 105)) (PreH3 : (ch_pre <> 101)) (PreH4 : (ch_pre <> 97)) (PreH5 : (ch_pre <> 85)) (PreH6 : (ch_pre <> 79)) (PreH7 : (ch_pre <> 73)) (PreH8 : (ch_pre <> 69)) (PreH9 : (ch_pre <> 65)) ,
  (is_vowel 111 )
.

Definition is_vowel_code_return_wit_4 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 105 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_4_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 105)) (PreH2 : (ch_pre <> 101)) (PreH3 : (ch_pre <> 97)) (PreH4 : (ch_pre <> 85)) (PreH5 : (ch_pre <> 79)) (PreH6 : (ch_pre <> 73)) (PreH7 : (ch_pre <> 69)) (PreH8 : (ch_pre <> 65)) ,
  (is_vowel 105 )
.

Definition is_vowel_code_return_wit_5 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 101 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_5_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 101)) (PreH2 : (ch_pre <> 97)) (PreH3 : (ch_pre <> 85)) (PreH4 : (ch_pre <> 79)) (PreH5 : (ch_pre <> 73)) (PreH6 : (ch_pre <> 69)) (PreH7 : (ch_pre <> 65)) ,
  (is_vowel 101 )
.

Definition is_vowel_code_return_wit_6 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 97 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_6_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 97)) (PreH2 : (ch_pre <> 85)) (PreH3 : (ch_pre <> 79)) (PreH4 : (ch_pre <> 73)) (PreH5 : (ch_pre <> 69)) (PreH6 : (ch_pre <> 65)) ,
  (is_vowel 97 )
.

Definition is_vowel_code_return_wit_7 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 85 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_7_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 85)) (PreH2 : (ch_pre <> 79)) (PreH3 : (ch_pre <> 73)) (PreH4 : (ch_pre <> 69)) (PreH5 : (ch_pre <> 65)) ,
  (is_vowel 85 )
.

Definition is_vowel_code_return_wit_8 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 79 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_8_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 79)) (PreH2 : (ch_pre <> 73)) (PreH3 : (ch_pre <> 69)) (PreH4 : (ch_pre <> 65)) ,
  (is_vowel 79 )
.

Definition is_vowel_code_return_wit_9 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 73 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_9_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 73)) (PreH2 : (ch_pre <> 69)) (PreH3 : (ch_pre <> 65)) ,
  (is_vowel 73 )
.

Definition is_vowel_code_return_wit_10 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) ,
  TT && emp 
|--
  “ (is_vowel 69 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_10_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 69)) (PreH2 : (ch_pre <> 65)) ,
  (is_vowel 69 )
.

Definition is_vowel_code_return_wit_11 := 
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) ,
  TT && emp 
|--
  “ (1 = 1) ” 
  &&  “ (is_vowel ch_pre ) ”
  &&  emp
) \/
(
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) ,
  TT && emp 
|--
  “ (is_vowel 65 ) ”
  &&  emp
).

Definition is_vowel_code_return_wit_11_split_goal_1 := 
forall (ch_pre: Z) (PreH1 : (ch_pre = 65)) ,
  (is_vowel 65 )
.

(*----- Function p118_get_closest_vowel -----*)

Definition p118_get_closest_vowel_safety_wit_1 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_2 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_3 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_4 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_5 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_6 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_7 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p118_get_closest_vowel_safety_wit_8 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_9 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval < 3)) (PreH4 : (retval = len)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full retval_2 0 (@nil Z) )
  **  (CharArray.undef_seg retval_2 0 1 )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_10 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval < 3)) (PreH4 : (retval = len)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full retval_2 0 (@nil Z) )
  **  (CharArray.undef_seg retval_2 0 1 )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_11 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ ((retval - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 2 )) ”
.

Definition p118_get_closest_vowel_safety_wit_12 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p118_get_closest_vowel_safety_wit_13 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (cur_vowel: Z) (left: Z) (right: Z) (cur: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (0 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : (no_candidate_after i l )) ,
  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_14 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (cur_vowel: Z) (left: Z) (right: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p118_get_closest_vowel_safety_wit_15 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (cur_vowel: Z) (left: Z) (right: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_16 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (cur_vowel: Z) (left: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p118_get_closest_vowel_safety_wit_17 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (cur_vowel: Z) (left: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_18 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ~((is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (i >= 1)) (PreH5 : (3 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_118_pre l )) (PreH9 : (ascii_range l )) (PreH10 : (alpha_range l )) (PreH11 : (0 <= i)) (PreH12 : (i <= (len - 2 ))) (PreH13 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_19 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (i >= 1)) (PreH5 : (3 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_118_pre l )) (PreH9 : (ascii_range l )) (PreH10 : (alpha_range l )) (PreH11 : (0 <= i)) (PreH12 : (i <= (len - 2 ))) (PreH13 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_20 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (retval = 0)) (PreH3 : ~((is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_21 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (right_vowel: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : (retval = 1)) (PreH3 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_22 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH3 : (retval = 1)) (PreH4 : (retval = 1)) (PreH5 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH6 : (0 <= (len + 1 ))) (PreH7 : (i >= 1)) (PreH8 : (3 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_118_pre l )) (PreH12 : (ascii_range l )) (PreH13 : (alpha_range l )) (PreH14 : (0 <= i)) (PreH15 : (i <= (len - 2 ))) (PreH16 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_23 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 1)) (PreH2 : (is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH3 : (retval = 1)) (PreH4 : (retval = 1)) (PreH5 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH6 : (0 <= (len + 1 ))) (PreH7 : (i >= 1)) (PreH8 : (3 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_118_pre l )) (PreH12 : (ascii_range l )) (PreH13 : (alpha_range l )) (PreH14 : (0 <= i)) (PreH15 : (i <= (len - 2 ))) (PreH16 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_24 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = 0)) (PreH3 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_25 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (left_vowel: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_26 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_2 = 0)) (PreH5 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH6 : (retval = 1)) (PreH7 : (retval = 1)) (PreH8 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH9 : (0 <= (len + 1 ))) (PreH10 : (i >= 1)) (PreH11 : (3 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_118_pre l )) (PreH15 : (ascii_range l )) (PreH16 : (alpha_range l )) (PreH17 : (0 <= i)) (PreH18 : (i <= (len - 2 ))) (PreH19 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> retval_3)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_27 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 1)) (PreH2 : (is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH3 : (retval_2 = 0)) (PreH4 : (retval_2 = 0)) (PreH5 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH6 : (retval = 1)) (PreH7 : (retval = 1)) (PreH8 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH9 : (0 <= (len + 1 ))) (PreH10 : (i >= 1)) (PreH11 : (3 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_118_pre l )) (PreH15 : (ascii_range l )) (PreH16 : (alpha_range l )) (PreH17 : (0 <= i)) (PreH18 : (i <= (len - 2 ))) (PreH19 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> retval_3)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_28 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> retval_3)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_29 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "right" ) )) # Int  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "left" ) )) # Int  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "cur_vowel" ) )) # Int  |-> retval)
  **  ((( &( "right_vowel" ) )) # Int  |-> retval_2)
  **  ((( &( "left_vowel" ) )) # Int  |-> retval_3)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p118_get_closest_vowel_safety_wit_30 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : (cur = (Znth (i) (l) (0)))) (PreH10 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH11 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH12 : (closest_vowel_candidate l i )) (PreH13 : (no_candidate_after i l )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p118_get_closest_vowel_safety_wit_31 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : (1 <= i)) (PreH10 : (i <= (len - 2 ))) (PreH11 : (cur = (Znth (i) (l) (0)))) (PreH12 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH13 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH14 : (closest_vowel_candidate l i )) (PreH15 : (no_candidate_after i l )) ,
  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 2 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_32 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (retval: Z) (PreH1 : (0 <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : (1 <= i)) (PreH11 : (i <= (len - 2 ))) (PreH12 : (cur = (Znth (i) (l) (0)))) (PreH13 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH14 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH15 : (closest_vowel_candidate l i )) (PreH16 : (no_candidate_after i l )) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_33 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (retval: Z) (PreH1 : (0 <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : (1 <= i)) (PreH11 : (i <= (len - 2 ))) (PreH12 : (cur = (Znth (i) (l) (0)))) (PreH13 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH14 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH15 : (closest_vowel_candidate l i )) (PreH16 : (no_candidate_after i l )) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_34 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : ~((closest_vowel_candidate l i ))) (PreH10 : (no_candidate_after i l )) ,
  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p118_get_closest_vowel_safety_wit_35 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : ~((closest_vowel_candidate l i ))) (PreH10 : (no_candidate_after i l )) ,
  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_36 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (i = 0)) (PreH8 : (no_candidate_after 0 l )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p118_get_closest_vowel_safety_wit_37 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : (i = 0)) (PreH10 : (no_candidate_after 0 l )) ,
  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 1 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_safety_wit_38 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : (i = 0)) (PreH10 : (no_candidate_after 0 l )) ,
  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 1 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p118_get_closest_vowel_entail_wit_1 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= (retval - 2 )) ” 
  &&  “ ((retval - 2 ) <= (len - 2 )) ” 
  &&  “ (no_candidate_after (retval - 2 ) l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (no_candidate_after (len - 2 ) l ) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (no_candidate_after (len - 2 ) l )
.

Definition p118_get_closest_vowel_entail_wit_2 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i) (l) (0))) ” 
  &&  “ ((Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i + 1 )) (l) (0))) ” 
  &&  “ ((Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i - 1 )) (l) (0))) ” 
  &&  “ (closest_vowel_candidate l i ) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ (closest_vowel_candidate l i ) ” 
  &&  “ ((Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i - 1 )) (l) (0))) ” 
  &&  “ ((Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i + 1 )) (l) (0))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i) (l) (0))) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  (closest_vowel_candidate l i )
.

Definition p118_get_closest_vowel_entail_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  ((Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i - 1 )) (l) (0)))
.

Definition p118_get_closest_vowel_entail_wit_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  ((Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((i + 1 )) (l) (0)))
.

Definition p118_get_closest_vowel_entail_wit_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (retval_3 = 0)) (PreH3 : ~((is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i) (l) (0)))
.

Definition p118_get_closest_vowel_entail_wit_3_1 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ ~((closest_vowel_candidate l i )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ ~((closest_vowel_candidate l i )) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_3_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_3 = 1)) (PreH3 : (is_vowel (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval_2 = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH7 : (retval = 1)) (PreH8 : (retval = 1)) (PreH9 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH10 : (0 <= (len + 1 ))) (PreH11 : (i >= 1)) (PreH12 : (3 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_118_pre l )) (PreH16 : (ascii_range l )) (PreH17 : (alpha_range l )) (PreH18 : (0 <= i)) (PreH19 : (i <= (len - 2 ))) (PreH20 : (no_candidate_after i l )) ,
  ~((closest_vowel_candidate l i ))
.

Definition p118_get_closest_vowel_entail_wit_3_2 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ ~((closest_vowel_candidate l i )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ ~((closest_vowel_candidate l i )) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_3_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  ~((closest_vowel_candidate l i ))
.

Definition p118_get_closest_vowel_entail_wit_3_3 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ ~((closest_vowel_candidate l i )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ ~((closest_vowel_candidate l i )) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_3_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : (retval = 0)) (PreH3 : ~((is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  ~((closest_vowel_candidate l i ))
.

Definition p118_get_closest_vowel_entail_wit_4 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : ~((closest_vowel_candidate l i ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= (i - 1 )) ” 
  &&  “ ((i - 1 ) <= (len - 2 )) ” 
  &&  “ (no_candidate_after (i - 1 ) l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : ~((closest_vowel_candidate l i ))) (PreH10 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ (no_candidate_after (i - 1 ) l ) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : ~((closest_vowel_candidate l i ))) (PreH10 : (no_candidate_after i l )) ,
  (no_candidate_after (i - 1 ) l )
.

Definition p118_get_closest_vowel_entail_wit_5 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (i = 0) ” 
  &&  “ (no_candidate_after 0 l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  TT && emp 
|--
  “ (no_candidate_after 0 l ) ”
  &&  emp
).

Definition p118_get_closest_vowel_entail_wit_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (no_candidate_after 0 l )
.

Definition p118_get_closest_vowel_return_wit_1 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (0 <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : (i = 0)) (PreH11 : (no_candidate_after 0 l )) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg retval (0 + 1 ) 1 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_n: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_n)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = out_n) ” 
  &&  “ (0 <= out_n) ” 
  &&  “ (out_n <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval (out_n + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (0 <= (0 + 1 ))) (PreH2 : (0 <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (3 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_118_pre l )) (PreH9 : (ascii_range l )) (PreH10 : (alpha_range l )) (PreH11 : (i = 0)) (PreH12 : (no_candidate_after 0 l )) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p118_get_closest_vowel_return_wit_2 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (i: Z) (retval: Z) (PreH1 : (0 <= (0 + 1 ))) (PreH2 : (0 <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (3 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_118_pre l )) (PreH9 : (ascii_range l )) (PreH10 : (alpha_range l )) (PreH11 : (1 <= i)) (PreH12 : (i <= (len - 2 ))) (PreH13 : (cur = (Znth (i) (l) (0)))) (PreH14 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH15 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH16 : (closest_vowel_candidate l i )) (PreH17 : (no_candidate_after i l )) ,
  (CharArray.full retval ((0 + 1 ) + 1 ) (app ((app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg retval ((0 + 1 ) + 1 ) 2 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_n: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_n)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = out_n) ” 
  &&  “ (0 <= out_n) ” 
  &&  “ (out_n <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval (out_n + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((0 + 1 ) + 1 ))) (PreH2 : (0 <= (0 + 1 ))) (PreH3 : (0 <= 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= (len + 1 ))) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (1 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (cur = (Znth (i) (l) (0)))) (PreH15 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH16 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH17 : (closest_vowel_candidate l i )) (PreH18 : (no_candidate_after i l )) ,
  (CharArray.full retval ((0 + 1 ) + 1 ) (app ((app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p118_get_closest_vowel_return_wit_3 := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (0 <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (retval_2 < 3)) (PreH5 : (retval_2 = len)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_118_pre l )) (PreH11 : (ascii_range l )) (PreH12 : (alpha_range l )) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg retval (0 + 1 ) 1 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_n: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_n)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = out_n) ” 
  &&  “ (0 <= out_n) ” 
  &&  “ (out_n <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval (out_n + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (0 <= (0 + 1 ))) (PreH2 : (0 <= 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (retval_2 < 3)) (PreH6 : (retval_2 = len)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_118_pre l )) (PreH12 : (ascii_range l )) (PreH13 : (alpha_range l )) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= 1) ” 
  &&  “ (problem_118_spec l out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p118_get_closest_vowel_partial_solve_wit_1_pure := 
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (word_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p118_get_closest_vowel_partial_solve_wit_1_pure_split_goal_1 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "left_vowel" ) )) # Int  |->_)
  **  ((( &( "right_vowel" ) )) # Int  |->_)
  **  ((( &( "cur_vowel" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p118_get_closest_vowel_partial_solve_wit_1_aux := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_1 := p118_get_closest_vowel_partial_solve_wit_1_pure -> p118_get_closest_vowel_partial_solve_wit_1_aux.

Definition p118_get_closest_vowel_partial_solve_wit_2_pure := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "left_vowel" ) )) # Int  |-> 0)
  **  ((( &( "right_vowel" ) )) # Int  |-> 0)
  **  ((( &( "cur_vowel" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> 0)
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
|--
  “ (1 > 0) ”
.

Definition p118_get_closest_vowel_partial_solve_wit_2_aux := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval < 3) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_2 := p118_get_closest_vowel_partial_solve_wit_2_pure -> p118_get_closest_vowel_partial_solve_wit_2_aux.

Definition p118_get_closest_vowel_partial_solve_wit_3 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval < 3)) (PreH4 : (retval = len)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full retval_2 0 (@nil Z) )
  **  (CharArray.undef_seg retval_2 0 1 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval < 3) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((retval_2 + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval_2 0 0 1 )
  **  (CharArray.full retval_2 0 (@nil Z) )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_4 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (((word_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i word_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_5 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (((word_pre + ((i + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i word_pre (i + 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_6 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (((word_pre + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i word_pre (i - 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_7 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= 1)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_118_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (alpha_range l )) (PreH8 : (0 <= i)) (PreH9 : (i <= (len - 2 ))) (PreH10 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_8 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (retval = 1)) (PreH3 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (i >= 1)) (PreH6 : (3 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_118_pre l )) (PreH10 : (ascii_range l )) (PreH11 : (alpha_range l )) (PreH12 : (0 <= i)) (PreH13 : (i <= (len - 2 ))) (PreH14 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval = 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_9 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ))) (PreH4 : (retval = 1)) (PreH5 : (retval = 1)) (PreH6 : (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) )) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (i >= 1)) (PreH9 : (3 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_118_pre l )) (PreH13 : (ascii_range l )) (PreH14 : (alpha_range l )) (PreH15 : (0 <= i)) (PreH16 : (i <= (len - 2 ))) (PreH17 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 = 0) ” 
  &&  “ ~((is_vowel (Znth (i + 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )) ” 
  &&  “ (retval = 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (is_vowel (Znth i (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= 1) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_10_pure := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : (cur = (Znth (i) (l) (0)))) (PreH10 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH11 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH12 : (closest_vowel_candidate l i )) (PreH13 : (no_candidate_after i l )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 > 0) ”
.

Definition p118_get_closest_vowel_partial_solve_wit_10_aux := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (1 <= i)) (PreH8 : (i <= (len - 2 ))) (PreH9 : (cur = (Znth (i) (l) (0)))) (PreH10 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH11 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH12 : (closest_vowel_candidate l i )) (PreH13 : (no_candidate_after i l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (cur = (Znth (i) (l) (0))) ” 
  &&  “ (right = (Znth ((i + 1 )) (l) (0))) ” 
  &&  “ (left = (Znth ((i - 1 )) (l) (0))) ” 
  &&  “ (closest_vowel_candidate l i ) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_10 := p118_get_closest_vowel_partial_solve_wit_10_pure -> p118_get_closest_vowel_partial_solve_wit_10_aux.

Definition p118_get_closest_vowel_partial_solve_wit_11 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : (1 <= i)) (PreH10 : (i <= (len - 2 ))) (PreH11 : (cur = (Znth (i) (l) (0)))) (PreH12 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH13 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH14 : (closest_vowel_candidate l i )) (PreH15 : (no_candidate_after i l )) ,
  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 2 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (cur = (Znth (i) (l) (0))) ” 
  &&  “ (right = (Znth ((i + 1 )) (l) (0))) ” 
  &&  “ (left = (Znth ((i - 1 )) (l) (0))) ” 
  &&  “ (closest_vowel_candidate l i ) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
  **  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_12 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (i: Z) (retval: Z) (PreH1 : (0 <= 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_118_pre l )) (PreH8 : (ascii_range l )) (PreH9 : (alpha_range l )) (PreH10 : (1 <= i)) (PreH11 : (i <= (len - 2 ))) (PreH12 : (cur = (Znth (i) (l) (0)))) (PreH13 : (right = (Znth ((i + 1 )) (l) (0)))) (PreH14 : (left = (Znth ((i - 1 )) (l) (0)))) (PreH15 : (closest_vowel_candidate l i )) (PreH16 : (no_candidate_after i l )) ,
  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (0 + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (len - 2 )) ” 
  &&  “ (cur = (Znth (i) (l) (0))) ” 
  &&  “ (right = (Znth ((i + 1 )) (l) (0))) ” 
  &&  “ (left = (Znth ((i - 1 )) (l) (0))) ” 
  &&  “ (closest_vowel_candidate l i ) ” 
  &&  “ (no_candidate_after i l ) ”
  &&  (((retval + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (CharArray.full retval (0 + 1 ) (app ((@nil Z)) ((cons ((signed_last_nbits (cur) (8))) ((@nil Z))))) )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_13_pure := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (cur: Z) (right: Z) (left: Z) (cur_vowel: Z) (right_vowel: Z) (left_vowel: Z) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (i = 0)) (PreH8 : (no_candidate_after 0 l )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "word" ) )) # Ptr  |-> word_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "cur_vowel" ) )) # Int  |-> cur_vowel)
  **  ((( &( "right_vowel" ) )) # Int  |-> right_vowel)
  **  ((( &( "left_vowel" ) )) # Int  |-> left_vowel)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 > 0) ”
.

Definition p118_get_closest_vowel_partial_solve_wit_13_aux := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (3 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_118_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (alpha_range l )) (PreH7 : (i = 0)) (PreH8 : (no_candidate_after 0 l )) ,
  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (i = 0) ” 
  &&  “ (no_candidate_after 0 l ) ”
  &&  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p118_get_closest_vowel_partial_solve_wit_13 := p118_get_closest_vowel_partial_solve_wit_13_pure -> p118_get_closest_vowel_partial_solve_wit_13_aux.

Definition p118_get_closest_vowel_partial_solve_wit_14 := 
forall (word_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_118_pre l )) (PreH7 : (ascii_range l )) (PreH8 : (alpha_range l )) (PreH9 : (i = 0)) (PreH10 : (no_candidate_after 0 l )) ,
  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 1 )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_118_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (alpha_range l ) ” 
  &&  “ (i = 0) ” 
  &&  “ (no_candidate_after 0 l ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 1 )
  **  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.full word_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_is_vowel_code_safety_wit_1 : is_vowel_code_safety_wit_1.
Axiom proof_of_is_vowel_code_safety_wit_2 : is_vowel_code_safety_wit_2.
Axiom proof_of_is_vowel_code_safety_wit_3 : is_vowel_code_safety_wit_3.
Axiom proof_of_is_vowel_code_safety_wit_4 : is_vowel_code_safety_wit_4.
Axiom proof_of_is_vowel_code_safety_wit_5 : is_vowel_code_safety_wit_5.
Axiom proof_of_is_vowel_code_safety_wit_6 : is_vowel_code_safety_wit_6.
Axiom proof_of_is_vowel_code_safety_wit_7 : is_vowel_code_safety_wit_7.
Axiom proof_of_is_vowel_code_safety_wit_8 : is_vowel_code_safety_wit_8.
Axiom proof_of_is_vowel_code_safety_wit_9 : is_vowel_code_safety_wit_9.
Axiom proof_of_is_vowel_code_safety_wit_10 : is_vowel_code_safety_wit_10.
Axiom proof_of_is_vowel_code_safety_wit_11 : is_vowel_code_safety_wit_11.
Axiom proof_of_is_vowel_code_safety_wit_12 : is_vowel_code_safety_wit_12.
Axiom proof_of_is_vowel_code_safety_wit_13 : is_vowel_code_safety_wit_13.
Axiom proof_of_is_vowel_code_safety_wit_14 : is_vowel_code_safety_wit_14.
Axiom proof_of_is_vowel_code_safety_wit_15 : is_vowel_code_safety_wit_15.
Axiom proof_of_is_vowel_code_safety_wit_16 : is_vowel_code_safety_wit_16.
Axiom proof_of_is_vowel_code_safety_wit_17 : is_vowel_code_safety_wit_17.
Axiom proof_of_is_vowel_code_safety_wit_18 : is_vowel_code_safety_wit_18.
Axiom proof_of_is_vowel_code_safety_wit_19 : is_vowel_code_safety_wit_19.
Axiom proof_of_is_vowel_code_safety_wit_20 : is_vowel_code_safety_wit_20.
Axiom proof_of_is_vowel_code_safety_wit_21 : is_vowel_code_safety_wit_21.
Axiom proof_of_is_vowel_code_return_wit_1 : is_vowel_code_return_wit_1.
Axiom proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Axiom proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Axiom proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Axiom proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Axiom proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Axiom proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Axiom proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Axiom proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Axiom proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Axiom proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Axiom proof_of_p118_get_closest_vowel_safety_wit_1 : p118_get_closest_vowel_safety_wit_1.
Axiom proof_of_p118_get_closest_vowel_safety_wit_2 : p118_get_closest_vowel_safety_wit_2.
Axiom proof_of_p118_get_closest_vowel_safety_wit_3 : p118_get_closest_vowel_safety_wit_3.
Axiom proof_of_p118_get_closest_vowel_safety_wit_4 : p118_get_closest_vowel_safety_wit_4.
Axiom proof_of_p118_get_closest_vowel_safety_wit_5 : p118_get_closest_vowel_safety_wit_5.
Axiom proof_of_p118_get_closest_vowel_safety_wit_6 : p118_get_closest_vowel_safety_wit_6.
Axiom proof_of_p118_get_closest_vowel_safety_wit_7 : p118_get_closest_vowel_safety_wit_7.
Axiom proof_of_p118_get_closest_vowel_safety_wit_8 : p118_get_closest_vowel_safety_wit_8.
Axiom proof_of_p118_get_closest_vowel_safety_wit_9 : p118_get_closest_vowel_safety_wit_9.
Axiom proof_of_p118_get_closest_vowel_safety_wit_10 : p118_get_closest_vowel_safety_wit_10.
Axiom proof_of_p118_get_closest_vowel_safety_wit_11 : p118_get_closest_vowel_safety_wit_11.
Axiom proof_of_p118_get_closest_vowel_safety_wit_12 : p118_get_closest_vowel_safety_wit_12.
Axiom proof_of_p118_get_closest_vowel_safety_wit_13 : p118_get_closest_vowel_safety_wit_13.
Axiom proof_of_p118_get_closest_vowel_safety_wit_14 : p118_get_closest_vowel_safety_wit_14.
Axiom proof_of_p118_get_closest_vowel_safety_wit_15 : p118_get_closest_vowel_safety_wit_15.
Axiom proof_of_p118_get_closest_vowel_safety_wit_16 : p118_get_closest_vowel_safety_wit_16.
Axiom proof_of_p118_get_closest_vowel_safety_wit_17 : p118_get_closest_vowel_safety_wit_17.
Axiom proof_of_p118_get_closest_vowel_safety_wit_18 : p118_get_closest_vowel_safety_wit_18.
Axiom proof_of_p118_get_closest_vowel_safety_wit_19 : p118_get_closest_vowel_safety_wit_19.
Axiom proof_of_p118_get_closest_vowel_safety_wit_20 : p118_get_closest_vowel_safety_wit_20.
Axiom proof_of_p118_get_closest_vowel_safety_wit_21 : p118_get_closest_vowel_safety_wit_21.
Axiom proof_of_p118_get_closest_vowel_safety_wit_22 : p118_get_closest_vowel_safety_wit_22.
Axiom proof_of_p118_get_closest_vowel_safety_wit_23 : p118_get_closest_vowel_safety_wit_23.
Axiom proof_of_p118_get_closest_vowel_safety_wit_24 : p118_get_closest_vowel_safety_wit_24.
Axiom proof_of_p118_get_closest_vowel_safety_wit_25 : p118_get_closest_vowel_safety_wit_25.
Axiom proof_of_p118_get_closest_vowel_safety_wit_26 : p118_get_closest_vowel_safety_wit_26.
Axiom proof_of_p118_get_closest_vowel_safety_wit_27 : p118_get_closest_vowel_safety_wit_27.
Axiom proof_of_p118_get_closest_vowel_safety_wit_28 : p118_get_closest_vowel_safety_wit_28.
Axiom proof_of_p118_get_closest_vowel_safety_wit_29 : p118_get_closest_vowel_safety_wit_29.
Axiom proof_of_p118_get_closest_vowel_safety_wit_30 : p118_get_closest_vowel_safety_wit_30.
Axiom proof_of_p118_get_closest_vowel_safety_wit_31 : p118_get_closest_vowel_safety_wit_31.
Axiom proof_of_p118_get_closest_vowel_safety_wit_32 : p118_get_closest_vowel_safety_wit_32.
Axiom proof_of_p118_get_closest_vowel_safety_wit_33 : p118_get_closest_vowel_safety_wit_33.
Axiom proof_of_p118_get_closest_vowel_safety_wit_34 : p118_get_closest_vowel_safety_wit_34.
Axiom proof_of_p118_get_closest_vowel_safety_wit_35 : p118_get_closest_vowel_safety_wit_35.
Axiom proof_of_p118_get_closest_vowel_safety_wit_36 : p118_get_closest_vowel_safety_wit_36.
Axiom proof_of_p118_get_closest_vowel_safety_wit_37 : p118_get_closest_vowel_safety_wit_37.
Axiom proof_of_p118_get_closest_vowel_safety_wit_38 : p118_get_closest_vowel_safety_wit_38.
Axiom proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Axiom proof_of_p118_get_closest_vowel_entail_wit_2 : p118_get_closest_vowel_entail_wit_2.
Axiom proof_of_p118_get_closest_vowel_entail_wit_3_1 : p118_get_closest_vowel_entail_wit_3_1.
Axiom proof_of_p118_get_closest_vowel_entail_wit_3_2 : p118_get_closest_vowel_entail_wit_3_2.
Axiom proof_of_p118_get_closest_vowel_entail_wit_3_3 : p118_get_closest_vowel_entail_wit_3_3.
Axiom proof_of_p118_get_closest_vowel_entail_wit_4 : p118_get_closest_vowel_entail_wit_4.
Axiom proof_of_p118_get_closest_vowel_entail_wit_5 : p118_get_closest_vowel_entail_wit_5.
Axiom proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Axiom proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Axiom proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_1_pure : p118_get_closest_vowel_partial_solve_wit_1_pure.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_1 : p118_get_closest_vowel_partial_solve_wit_1.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_2_pure : p118_get_closest_vowel_partial_solve_wit_2_pure.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_2 : p118_get_closest_vowel_partial_solve_wit_2.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_3 : p118_get_closest_vowel_partial_solve_wit_3.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_4 : p118_get_closest_vowel_partial_solve_wit_4.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_5 : p118_get_closest_vowel_partial_solve_wit_5.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_6 : p118_get_closest_vowel_partial_solve_wit_6.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_7 : p118_get_closest_vowel_partial_solve_wit_7.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_8 : p118_get_closest_vowel_partial_solve_wit_8.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_9 : p118_get_closest_vowel_partial_solve_wit_9.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_10_pure : p118_get_closest_vowel_partial_solve_wit_10_pure.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_10 : p118_get_closest_vowel_partial_solve_wit_10.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_11 : p118_get_closest_vowel_partial_solve_wit_11.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_12 : p118_get_closest_vowel_partial_solve_wit_12.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_13_pure : p118_get_closest_vowel_partial_solve_wit_13_pure.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_13 : p118_get_closest_vowel_partial_solve_wit_13.
Axiom proof_of_p118_get_closest_vowel_partial_solve_wit_14 : p118_get_closest_vowel_partial_solve_wit_14.

End VC_Correct.
