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
Require Import p153_Strongest_Extension.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function extension_strength -----*)

Definition extension_strength_safety_wit_1 := 
forall (s_pre: Z) (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  ((( &( "strength" ) )) # Int  |->_)
  **  (store_string s_pre str )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition extension_strength_safety_wit_2 := 
forall (s_pre: Z) (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |-> 0)
  **  (store_string s_pre str )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition extension_strength_safety_wit_3 := 
forall (s_pre: Z) (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  ((( &( "chr" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Int  |-> 0)
  **  (store_string s_pre str )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition extension_strength_safety_wit_4 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= j)) (PreH2 : (j < n)) (PreH3 : (n = (string_length (str)))) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : (valid_string str )) (PreH6 : (0 <= chr)) (PreH7 : (chr <= 127)) (PreH8 : (chr = (Znth (j) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_5 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 65)) (PreH2 : (0 <= j)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : (valid_string str )) (PreH7 : (0 <= chr)) (PreH8 : (chr <= 127)) (PreH9 : (chr = (Znth (j) (str) (0)))) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_6 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_7 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_8 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_9 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 90)) (PreH2 : (chr >= 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_10 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 65)) (PreH2 : (0 <= j)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : (valid_string str )) (PreH7 : (0 <= chr)) (PreH8 : (chr <= 127)) (PreH9 : (chr = (Znth (j) (str) (0)))) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_11 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_12 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr < 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_13 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_14 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_14_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_14_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_15 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_16 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_17 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_18 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_19 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_20 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_21 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_22 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_23 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_24 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_25 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_entail_wit_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  (store_string s_pre str )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (strength_scan_state_153 str 0 0 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str 0 0 ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition extension_strength_entail_wit_1_split_goal_1 := 
forall (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str 0 0 ) ”
.

Definition extension_strength_entail_wit_1_split_goal_2 := 
forall (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition extension_strength_entail_wit_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (j < n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (n = (string_length (str)))) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : (valid_string str )) (PreH7 : (strength_scan_state_153 str j strength )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) ,
  (store_string s_pre str )
|--
  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str j strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_split_goal_1 := 
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ”
.

Definition extension_strength_entail_wit_2_split_goal_2 := 
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) <= 127) ”
.

Definition extension_strength_entail_wit_2_split_goal_3 := 
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string (str)) 0)) ”
.

Definition extension_strength_entail_wit_3_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr < 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_1_split_goal_1 := 
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr < 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_3_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_2_split_goal_1 := 
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_3_3 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (0 <= j)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : (valid_string str )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr <= 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_3_split_goal_1 := 
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr <= 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
.

Definition extension_strength_entail_wit_3_4 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr > 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (n = (string_length (str)))) (PreH9 : ((string_length (str)) <= 100)) (PreH10 : (valid_string str )) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_4_split_goal_1 := 
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr > 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (n = (string_length (str)))) (PreH9 : ((string_length (str)) <= 100)) (PreH10 : (valid_string str )) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_3_5 := 
(
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (n = (string_length (str)))) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : (valid_string str )) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr <= 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (n = (string_length (str)))) (PreH9 : ((string_length (str)) <= 100)) (PreH10 : (valid_string str )) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_5_split_goal_1 := 
forall (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr <= 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (n = (string_length (str)))) (PreH9 : ((string_length (str)) <= 100)) (PreH10 : (valid_string str )) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
.

Definition extension_strength_entail_wit_4 := 
forall (s_pre: Z) (str: (@list Z)) (j: Z) (n: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= j)) (PreH2 : (j <= n)) (PreH3 : (n = (string_length (str)))) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : (valid_string str )) (PreH6 : (0 <= chr)) (PreH7 : (chr <= 127)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ (valid_string str ) ” 
  &&  “ (strength_scan_state_153 str j strength ) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ”
  &&  (store_string s_pre str )
.

Definition extension_strength_return_wit_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (j >= n)) (PreH2 : (0 <= j)) (PreH3 : (j <= n)) (PreH4 : (n = (string_length (str)))) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : (valid_string str )) (PreH7 : (strength_scan_state_153 str j strength )) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) ,
  (store_string s_pre str )
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  emp
).

Definition extension_strength_return_wit_1_split_goal_1 := 
forall (str: (@list Z)) (chr: Z) (strength: Z) (n: Z) (j: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (0 <= j)) (PreH4 : (j <= n)) (PreH5 : (n = (string_length (str)))) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : (valid_string str )) (PreH8 : (strength_scan_state_153 str j strength )) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
.

Definition extension_strength_partial_solve_wit_1_pure := 
forall (s_pre: Z) (str: (@list Z)) (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) <= 100)) (PreH3 : ((string_length (str)) < INT_MAX)) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ”
.

Definition extension_strength_partial_solve_wit_1_aux := 
forall (s_pre: Z) (str: (@list Z)) (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) <= 100)) (PreH3 : ((string_length (str)) < INT_MAX)) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (str)) + 1 )) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  (store_string s_pre str )
.

Definition extension_strength_partial_solve_wit_1 := extension_strength_partial_solve_wit_1_pure -> extension_strength_partial_solve_wit_1_aux.

(*----- Function Strongest_Extension -----*)

Definition Strongest_Extension_safety_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "strongest" ) )) # Ptr  |->_)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "strongest" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "strongest" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "strongest" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_5 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "strongest" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_6 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "strongest" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_7 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (strongest = 0)) (PreH13 : (cur = 0)) (PreH14 : (max = 0)) (PreH15 : (strength = 0)) (PreH16 : (best_idx = 0)) (PreH17 : (i = 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (cur: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (max = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH10 : (cur = 0)) (PreH11 : (strength = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength > max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength > max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength <= max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength <= max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_13 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur = 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur = 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_17 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_18 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur = 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_19 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_20 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_21 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_22 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_23 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_24 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_25 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_26 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_27 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_28 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_29 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_30 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_31 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
.

Definition Strongest_Extension_safety_wit_32 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
.

Definition Strongest_Extension_safety_wit_33 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_34 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_35 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_36 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_37 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_38 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_entail_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (strongest = 0)) (PreH13 : (cur = 0)) (PreH14 : (max = 0)) (PreH15 : (strength = 0)) (PreH16 : (best_idx = 0)) (PreH17 : (i = 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_3 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (0 < extensions_size_pre)) (PreH8 : (extensions_size_pre <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : (max = 0)) (PreH17 : (strength = 0)) (PreH18 : (best_idx = 0)) (PreH19 : (i = 0)) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ” 
  &&  “ (cur = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (0 < extensions_size_pre)) (PreH8 : (extensions_size_pre <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : (max = 0)) (PreH17 : (strength = 0)) (PreH18 : (best_idx = 0)) (PreH19 : (i = 0)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_3_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (0 < extensions_size_pre)) (PreH8 : (extensions_size_pre <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : (max = 0)) (PreH17 : (strength = 0)) (PreH18 : (best_idx = 0)) (PreH19 : (i = 0)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (cur: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (max = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH10 : (cur = 0)) (PreH11 : (strength = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (strongest: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (EX (strongest_2: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx max ) ” 
  &&  “ (strongest_2 <> 0) ” 
  &&  “ (1 < 1) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest_2)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_5_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (cur: Z) (strongest: Z) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (i < extensions_size_pre)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (1 < i)) (PreH12 : (cur <> 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (1 < i) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) ))
  ||
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (i = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_5_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (cur: Z) (strongest: Z) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (i < extensions_size_pre)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (i = 1)) (PreH12 : (cur = 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (1 < i) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) ))
  ||
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (i = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_6_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (best_prefix_state_153 rows i best_idx max )) (PreH9 : (strongest <> 0)) (PreH10 : (i = 1)) (PreH11 : (cur = 0)) (PreH12 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (row_ptr <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (i = 1)) (PreH12 : (cur = 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  TT && emp 
|--
  “ (row_ptr <> 0) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_6_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (i = 1)) (PreH12 : (cur = 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  TT && emp 
|--
  “ (row_ptr <> 0) ”
.

Definition Strongest_Extension_entail_wit_6_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (best_prefix_state_153 rows i best_idx max )) (PreH9 : (strongest <> 0)) (PreH10 : (1 < i)) (PreH11 : (cur <> 0)) (PreH12 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (row_ptr <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (1 < i)) (PreH12 : (cur <> 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  TT && emp 
|--
  “ (row_ptr <> 0) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_6_2_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (1 < i)) (PreH12 : (cur <> 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  TT && emp 
|--
  “ (row_ptr <> 0) ”
.

Definition Strongest_Extension_entail_wit_7 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i < extensions_size_pre)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (best_prefix_state_153 rows i best_idx max )) (PreH12 : (strongest <> 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : (row_ptr <> 0)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (row_ptr <> 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i < extensions_size_pre)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (best_prefix_state_153 rows i best_idx max )) (PreH12 : (strongest <> 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : (row_ptr <> 0)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_7_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (1 <= i)) (PreH8 : (i < extensions_size_pre)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (best_prefix_state_153 rows i best_idx max )) (PreH12 : (strongest <> 0)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : (row_ptr <> 0)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_8_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength > max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i strength ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ ((i + 1 ) = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i strength ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (1 < (i + 1 )) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_8_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (strength: Z) (strongest: Z) (cur: Z) (PreH1 : (strength <= max)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (strongest <> 0)) (PreH12 : (cur <> 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ ((i + 1 ) = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (1 < (i + 1 )) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_9_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (cur: Z) (strongest: Z) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (1 < i)) (PreH12 : (cur <> 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_9_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (cur: Z) (strongest: Z) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (best_prefix_state_153 rows i best_idx max )) (PreH10 : (strongest <> 0)) (PreH11 : (i = 1)) (PreH12 : (cur = 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (EX (row_ptr: Z) ,
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_10_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (strongest <> 0)) (PreH8 : (cur = 0)) (PreH9 : ((-100) <= strength)) (PreH10 : (strength <= 100)) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_10_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (strongest: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (strongest <> 0)) (PreH8 : (cur <> 0)) (PreH9 : ((-100) <= strength)) (PreH10 : (strength <= 100)) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_11_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (cur = 0)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_11_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (cur <> 0)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ))
.

Definition Strongest_Extension_entail_wit_12_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (out = 0)) (PreH14 : (n2 = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH20 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (retval = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + retval ) + 2 )) ” 
  &&  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (retval = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + retval ) + 2 )) ” 
  &&  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_12_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (out = 0)) (PreH14 : (n2 = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH19 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH20 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (retval = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + retval ) + 2 )) ” 
  &&  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (retval = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + retval ) + 2 )) ” 
  &&  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_13_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= n2)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < extensions_size_pre)) (PreH11 : (n1 = (string_length (class_l)))) (PreH12 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (0 < ((n1 + n2 ) + 2 ))) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : (out = 0)) (PreH19 : (cur <> 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_13_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= n2)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < extensions_size_pre)) (PreH11 : (n1 = (string_length (class_l)))) (PreH12 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (0 < ((n1 + n2 ) + 2 ))) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : (out = 0)) (PreH19 : (cur = 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_14_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= 1)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : ((Zlength (class_l)) = n1)) (PreH11 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (0 <= n1)) (PreH17 : (0 <= n2)) (PreH18 : (n2 < INT_MAX)) (PreH19 : (0 < ((n1 + n2 ) + 2 ))) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : (cur <> 0)) (PreH22 : ((-100) <= strength)) (PreH23 : (strength <= 100)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_14_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= 1)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : ((Zlength (class_l)) = n1)) (PreH11 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (0 <= n1)) (PreH17 : (0 <= n2)) (PreH18 : (n2 < INT_MAX)) (PreH19 : (0 < ((n1 + n2 ) + 2 ))) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : (cur = 0)) (PreH22 : ((-100) <= strength)) (PreH23 : (strength <= 100)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_15_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (0 <= 1)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < extensions_size_pre)) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (n2 < INT_MAX)) (PreH16 : (0 < ((n1 + n2 ) + 2 ))) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : (cur <> 0)) (PreH19 : ((-100) <= strength)) (PreH20 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_15_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (0 <= 1)) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < extensions_size_pre)) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (0 <= n1)) (PreH14 : (0 <= n2)) (PreH15 : (n2 < INT_MAX)) (PreH16 : (0 < ((n1 + n2 ) + 2 ))) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : (cur = 0)) (PreH19 : ((-100) <= strength)) (PreH20 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) ))
.

Definition Strongest_Extension_entail_wit_16_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (n1 = (string_length (class_l)))) (PreH11 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH15 : (0 <= n1)) (PreH16 : (0 <= n2)) (PreH17 : (n2 < INT_MAX)) (PreH18 : (0 < ((n1 + n2 ) + 2 ))) (PreH19 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH20 : (cur <> 0)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_16_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size_pre)) (PreH10 : (n1 = (string_length (class_l)))) (PreH11 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH15 : (0 <= n1)) (PreH16 : (0 <= n2)) (PreH17 : (n2 < INT_MAX)) (PreH18 : (0 < ((n1 + n2 ) + 2 ))) (PreH19 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH20 : (cur = 0)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (“ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_17_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.undef_seg out (((n1 + n2 ) + 1 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (strongest: Z)  (i: Z)  (out_l: (@list Z)) ,
  “ (out_l = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l ))
  ||
  (EX (strongest_2: Z)  (i_2: Z)  (out_l: (@list Z)) ,
  “ (out_l = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (i_2 = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (strongest_2 <> 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_2)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l ))
.

Definition Strongest_Extension_entail_wit_17_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.undef_seg out (((n1 + n2 ) + 1 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (EX (strongest: Z)  (i: Z)  (out_l: (@list Z)) ,
  “ (out_l = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l ))
  ||
  (EX (strongest_2: Z)  (i_2: Z)  (out_l: (@list Z)) ,
  “ (out_l = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (i_2 = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (strongest_2 <> 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_2)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l ))
.

Definition Strongest_Extension_return_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out_l_2: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (out_l_2 = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH6 : (i = extensions_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (0 <= n1)) (PreH12 : (n1 < INT_MAX)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (strongest <> 0)) (PreH18 : (cur <> 0)) (PreH19 : ((-100) <= strength)) (PreH20 : (strength <= 100)) (PreH21 : (problem_153_spec_z class_l rows out_l_2 )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
.

Definition Strongest_Extension_return_wit_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out_l_2: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (out_l_2 = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (valid_string class_l )) (PreH3 : ((string_length (class_l)) <= 100)) (PreH4 : ((string_length (class_l)) < INT_MAX)) (PreH5 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH6 : (i = extensions_size_pre)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size_pre)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : (0 <= n1)) (PreH12 : (n1 < INT_MAX)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (strongest <> 0)) (PreH18 : (cur = 0)) (PreH19 : ((-100) <= strength)) (PreH20 : (strength <= 100)) (PreH21 : (problem_153_spec_z class_l rows out_l_2 )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
.

Definition Strongest_Extension_partial_solve_wit_1_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (cur = 0)) (PreH13 : (max = 0)) (PreH14 : (strength = 0)) (PreH15 : (best_idx = 0)) (PreH16 : (i = 0)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_1_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (cur = 0)) (PreH13 : (max = 0)) (PreH14 : (strength = 0)) (PreH15 : (best_idx = 0)) (PreH16 : (i = 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (store_string row_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_1 := Strongest_Extension_partial_solve_wit_1_pure -> Strongest_Extension_partial_solve_wit_1_aux.

Definition Strongest_Extension_partial_solve_wit_2_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (best_prefix_state_153 rows i best_idx max )) (PreH9 : (strongest <> 0)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (row_ptr <> 0)) (PreH14 : ((-100) <= strength)) (PreH15 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_2_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (strongest: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (best_prefix_state_153 rows i best_idx max )) (PreH9 : (strongest <> 0)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (row_ptr <> 0)) (PreH14 : ((-100) <= strength)) (PreH15 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (row_ptr <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (store_string row_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_2 := Strongest_Extension_partial_solve_wit_2_pure -> Strongest_Extension_partial_solve_wit_2_aux.

Definition Strongest_Extension_partial_solve_wit_3_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_3_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur <> 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_partial_solve_wit_3 := Strongest_Extension_partial_solve_wit_3_pure -> Strongest_Extension_partial_solve_wit_3_aux.

Definition Strongest_Extension_partial_solve_wit_4_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur = 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_4_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (cur = 0)) (PreH8 : ((-100) <= strength)) (PreH9 : (strength <= 100)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_partial_solve_wit_4 := Strongest_Extension_partial_solve_wit_4_pure -> Strongest_Extension_partial_solve_wit_4_aux.

Definition Strongest_Extension_partial_solve_wit_5_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (out = 0)) (PreH11 : (n2 = 0)) (PreH12 : (cur = 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH17 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_5_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (out = 0)) (PreH11 : (n2 = 0)) (PreH12 : (cur = 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH17 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (out = 0) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_5 := Strongest_Extension_partial_solve_wit_5_pure -> Strongest_Extension_partial_solve_wit_5_aux.

Definition Strongest_Extension_partial_solve_wit_6_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (out = 0)) (PreH11 : (n2 = 0)) (PreH12 : (cur <> 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH17 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_6_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (out: Z) (n2: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (out = 0)) (PreH11 : (n2 = 0)) (PreH12 : (cur <> 0)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH17 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (out = 0) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_6 := Strongest_Extension_partial_solve_wit_6_pure -> Strongest_Extension_partial_solve_wit_6_aux.

Definition Strongest_Extension_partial_solve_wit_7_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_7_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_7 := Strongest_Extension_partial_solve_wit_7_pure -> Strongest_Extension_partial_solve_wit_7_aux.

Definition Strongest_Extension_partial_solve_wit_8_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_8_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (out: Z) (cur: Z) (strength: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 < ((n1 + n2 ) + 2 ))) (PreH13 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH14 : (out = 0)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_8 := Strongest_Extension_partial_solve_wit_8_pure -> Strongest_Extension_partial_solve_wit_8_aux.

Definition Strongest_Extension_partial_solve_wit_9_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : ((Zlength (class_l)) = n1)) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii class_l )) (PreH13 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (n2 < INT_MAX)) (PreH17 : (0 < ((n1 + n2 ) + 2 ))) (PreH18 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH19 : (cur = 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_9_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : ((Zlength (class_l)) = n1)) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii class_l )) (PreH13 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (n2 < INT_MAX)) (PreH17 : (0 < ((n1 + n2 ) + 2 ))) (PreH18 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH19 : (cur = 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full out n1 )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_9 := Strongest_Extension_partial_solve_wit_9_pure -> Strongest_Extension_partial_solve_wit_9_aux.

Definition Strongest_Extension_partial_solve_wit_10_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : ((Zlength (class_l)) = n1)) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii class_l )) (PreH13 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (n2 < INT_MAX)) (PreH17 : (0 < ((n1 + n2 ) + 2 ))) (PreH18 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH19 : (cur <> 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_10_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : ((Zlength (class_l)) = n1)) (PreH9 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (all_ascii class_l )) (PreH13 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : (0 <= n1)) (PreH15 : (0 <= n2)) (PreH16 : (n2 < INT_MAX)) (PreH17 : (0 < ((n1 + n2 ) + 2 ))) (PreH18 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH19 : (cur <> 0)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) ,
  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full out n1 )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_10 := Strongest_Extension_partial_solve_wit_10_pure -> Strongest_Extension_partial_solve_wit_10_aux.

Definition Strongest_Extension_partial_solve_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (0 <= 1) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (0 <= 1) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_13_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_13_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur = 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_13 := Strongest_Extension_partial_solve_wit_13_pure -> Strongest_Extension_partial_solve_wit_13_aux.

Definition Strongest_Extension_partial_solve_wit_14_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_14_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : (0 <= n1)) (PreH13 : (0 <= n2)) (PreH14 : (n2 < INT_MAX)) (PreH15 : (0 < ((n1 + n2 ) + 2 ))) (PreH16 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH17 : (cur <> 0)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.full row_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_partial_solve_wit_14 := Strongest_Extension_partial_solve_wit_14_pure -> Strongest_Extension_partial_solve_wit_14_aux.

Definition Strongest_Extension_partial_solve_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur = 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= 1) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur = 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_partial_solve_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (n1: Z) (n2: Z) (cur: Z) (strength: Z) (out: Z) (PreH1 : (valid_string class_l )) (PreH2 : ((string_length (class_l)) <= 100)) (PreH3 : ((string_length (class_l)) < INT_MAX)) (PreH4 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size_pre)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (0 <= n1)) (PreH11 : (0 <= n2)) (PreH12 : (n2 < INT_MAX)) (PreH13 : (0 < ((n1 + n2 ) + 2 ))) (PreH14 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH15 : (cur <> 0)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) ,
  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= 1) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 < ((n1 + n2 ) + 2 )) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ”
  &&  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + n1 ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_extension_strength_safety_wit_1 : extension_strength_safety_wit_1.
Axiom proof_of_extension_strength_safety_wit_2 : extension_strength_safety_wit_2.
Axiom proof_of_extension_strength_safety_wit_3 : extension_strength_safety_wit_3.
Axiom proof_of_extension_strength_safety_wit_4 : extension_strength_safety_wit_4.
Axiom proof_of_extension_strength_safety_wit_5 : extension_strength_safety_wit_5.
Axiom proof_of_extension_strength_safety_wit_6 : extension_strength_safety_wit_6.
Axiom proof_of_extension_strength_safety_wit_7 : extension_strength_safety_wit_7.
Axiom proof_of_extension_strength_safety_wit_8 : extension_strength_safety_wit_8.
Axiom proof_of_extension_strength_safety_wit_9 : extension_strength_safety_wit_9.
Axiom proof_of_extension_strength_safety_wit_10 : extension_strength_safety_wit_10.
Axiom proof_of_extension_strength_safety_wit_11 : extension_strength_safety_wit_11.
Axiom proof_of_extension_strength_safety_wit_12 : extension_strength_safety_wit_12.
Axiom proof_of_extension_strength_safety_wit_13 : extension_strength_safety_wit_13.
Axiom proof_of_extension_strength_safety_wit_14 : extension_strength_safety_wit_14.
Axiom proof_of_extension_strength_safety_wit_15 : extension_strength_safety_wit_15.
Axiom proof_of_extension_strength_safety_wit_16 : extension_strength_safety_wit_16.
Axiom proof_of_extension_strength_safety_wit_17 : extension_strength_safety_wit_17.
Axiom proof_of_extension_strength_safety_wit_18 : extension_strength_safety_wit_18.
Axiom proof_of_extension_strength_safety_wit_19 : extension_strength_safety_wit_19.
Axiom proof_of_extension_strength_safety_wit_20 : extension_strength_safety_wit_20.
Axiom proof_of_extension_strength_safety_wit_21 : extension_strength_safety_wit_21.
Axiom proof_of_extension_strength_safety_wit_22 : extension_strength_safety_wit_22.
Axiom proof_of_extension_strength_safety_wit_23 : extension_strength_safety_wit_23.
Axiom proof_of_extension_strength_safety_wit_24 : extension_strength_safety_wit_24.
Axiom proof_of_extension_strength_safety_wit_25 : extension_strength_safety_wit_25.
Axiom proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Axiom proof_of_extension_strength_entail_wit_2 : extension_strength_entail_wit_2.
Axiom proof_of_extension_strength_entail_wit_3_1 : extension_strength_entail_wit_3_1.
Axiom proof_of_extension_strength_entail_wit_3_2 : extension_strength_entail_wit_3_2.
Axiom proof_of_extension_strength_entail_wit_3_3 : extension_strength_entail_wit_3_3.
Axiom proof_of_extension_strength_entail_wit_3_4 : extension_strength_entail_wit_3_4.
Axiom proof_of_extension_strength_entail_wit_3_5 : extension_strength_entail_wit_3_5.
Axiom proof_of_extension_strength_entail_wit_4 : extension_strength_entail_wit_4.
Axiom proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Axiom proof_of_extension_strength_partial_solve_wit_1_pure : extension_strength_partial_solve_wit_1_pure.
Axiom proof_of_extension_strength_partial_solve_wit_1 : extension_strength_partial_solve_wit_1.
Axiom proof_of_Strongest_Extension_safety_wit_1 : Strongest_Extension_safety_wit_1.
Axiom proof_of_Strongest_Extension_safety_wit_2 : Strongest_Extension_safety_wit_2.
Axiom proof_of_Strongest_Extension_safety_wit_3 : Strongest_Extension_safety_wit_3.
Axiom proof_of_Strongest_Extension_safety_wit_4 : Strongest_Extension_safety_wit_4.
Axiom proof_of_Strongest_Extension_safety_wit_5 : Strongest_Extension_safety_wit_5.
Axiom proof_of_Strongest_Extension_safety_wit_6 : Strongest_Extension_safety_wit_6.
Axiom proof_of_Strongest_Extension_safety_wit_7 : Strongest_Extension_safety_wit_7.
Axiom proof_of_Strongest_Extension_safety_wit_8 : Strongest_Extension_safety_wit_8.
Axiom proof_of_Strongest_Extension_safety_wit_9 : Strongest_Extension_safety_wit_9.
Axiom proof_of_Strongest_Extension_safety_wit_10 : Strongest_Extension_safety_wit_10.
Axiom proof_of_Strongest_Extension_safety_wit_11 : Strongest_Extension_safety_wit_11.
Axiom proof_of_Strongest_Extension_safety_wit_12 : Strongest_Extension_safety_wit_12.
Axiom proof_of_Strongest_Extension_safety_wit_13 : Strongest_Extension_safety_wit_13.
Axiom proof_of_Strongest_Extension_safety_wit_14 : Strongest_Extension_safety_wit_14.
Axiom proof_of_Strongest_Extension_safety_wit_15 : Strongest_Extension_safety_wit_15.
Axiom proof_of_Strongest_Extension_safety_wit_16 : Strongest_Extension_safety_wit_16.
Axiom proof_of_Strongest_Extension_safety_wit_17 : Strongest_Extension_safety_wit_17.
Axiom proof_of_Strongest_Extension_safety_wit_18 : Strongest_Extension_safety_wit_18.
Axiom proof_of_Strongest_Extension_safety_wit_19 : Strongest_Extension_safety_wit_19.
Axiom proof_of_Strongest_Extension_safety_wit_20 : Strongest_Extension_safety_wit_20.
Axiom proof_of_Strongest_Extension_safety_wit_21 : Strongest_Extension_safety_wit_21.
Axiom proof_of_Strongest_Extension_safety_wit_22 : Strongest_Extension_safety_wit_22.
Axiom proof_of_Strongest_Extension_safety_wit_23 : Strongest_Extension_safety_wit_23.
Axiom proof_of_Strongest_Extension_safety_wit_24 : Strongest_Extension_safety_wit_24.
Axiom proof_of_Strongest_Extension_safety_wit_25 : Strongest_Extension_safety_wit_25.
Axiom proof_of_Strongest_Extension_safety_wit_26 : Strongest_Extension_safety_wit_26.
Axiom proof_of_Strongest_Extension_safety_wit_27 : Strongest_Extension_safety_wit_27.
Axiom proof_of_Strongest_Extension_safety_wit_28 : Strongest_Extension_safety_wit_28.
Axiom proof_of_Strongest_Extension_safety_wit_29 : Strongest_Extension_safety_wit_29.
Axiom proof_of_Strongest_Extension_safety_wit_30 : Strongest_Extension_safety_wit_30.
Axiom proof_of_Strongest_Extension_safety_wit_31 : Strongest_Extension_safety_wit_31.
Axiom proof_of_Strongest_Extension_safety_wit_32 : Strongest_Extension_safety_wit_32.
Axiom proof_of_Strongest_Extension_safety_wit_33 : Strongest_Extension_safety_wit_33.
Axiom proof_of_Strongest_Extension_safety_wit_34 : Strongest_Extension_safety_wit_34.
Axiom proof_of_Strongest_Extension_safety_wit_35 : Strongest_Extension_safety_wit_35.
Axiom proof_of_Strongest_Extension_safety_wit_36 : Strongest_Extension_safety_wit_36.
Axiom proof_of_Strongest_Extension_safety_wit_37 : Strongest_Extension_safety_wit_37.
Axiom proof_of_Strongest_Extension_safety_wit_38 : Strongest_Extension_safety_wit_38.
Axiom proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Axiom proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Axiom proof_of_Strongest_Extension_entail_wit_3 : Strongest_Extension_entail_wit_3.
Axiom proof_of_Strongest_Extension_entail_wit_4 : Strongest_Extension_entail_wit_4.
Axiom proof_of_Strongest_Extension_entail_wit_5_1 : Strongest_Extension_entail_wit_5_1.
Axiom proof_of_Strongest_Extension_entail_wit_5_2 : Strongest_Extension_entail_wit_5_2.
Axiom proof_of_Strongest_Extension_entail_wit_6_1 : Strongest_Extension_entail_wit_6_1.
Axiom proof_of_Strongest_Extension_entail_wit_6_2 : Strongest_Extension_entail_wit_6_2.
Axiom proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Axiom proof_of_Strongest_Extension_entail_wit_8_1 : Strongest_Extension_entail_wit_8_1.
Axiom proof_of_Strongest_Extension_entail_wit_8_2 : Strongest_Extension_entail_wit_8_2.
Axiom proof_of_Strongest_Extension_entail_wit_9_1 : Strongest_Extension_entail_wit_9_1.
Axiom proof_of_Strongest_Extension_entail_wit_9_2 : Strongest_Extension_entail_wit_9_2.
Axiom proof_of_Strongest_Extension_entail_wit_10_1 : Strongest_Extension_entail_wit_10_1.
Axiom proof_of_Strongest_Extension_entail_wit_10_2 : Strongest_Extension_entail_wit_10_2.
Axiom proof_of_Strongest_Extension_entail_wit_11_1 : Strongest_Extension_entail_wit_11_1.
Axiom proof_of_Strongest_Extension_entail_wit_11_2 : Strongest_Extension_entail_wit_11_2.
Axiom proof_of_Strongest_Extension_entail_wit_12_1 : Strongest_Extension_entail_wit_12_1.
Axiom proof_of_Strongest_Extension_entail_wit_12_2 : Strongest_Extension_entail_wit_12_2.
Axiom proof_of_Strongest_Extension_entail_wit_13_1 : Strongest_Extension_entail_wit_13_1.
Axiom proof_of_Strongest_Extension_entail_wit_13_2 : Strongest_Extension_entail_wit_13_2.
Axiom proof_of_Strongest_Extension_entail_wit_14_1 : Strongest_Extension_entail_wit_14_1.
Axiom proof_of_Strongest_Extension_entail_wit_14_2 : Strongest_Extension_entail_wit_14_2.
Axiom proof_of_Strongest_Extension_entail_wit_15_1 : Strongest_Extension_entail_wit_15_1.
Axiom proof_of_Strongest_Extension_entail_wit_15_2 : Strongest_Extension_entail_wit_15_2.
Axiom proof_of_Strongest_Extension_entail_wit_16_1 : Strongest_Extension_entail_wit_16_1.
Axiom proof_of_Strongest_Extension_entail_wit_16_2 : Strongest_Extension_entail_wit_16_2.
Axiom proof_of_Strongest_Extension_entail_wit_17_1 : Strongest_Extension_entail_wit_17_1.
Axiom proof_of_Strongest_Extension_entail_wit_17_2 : Strongest_Extension_entail_wit_17_2.
Axiom proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Axiom proof_of_Strongest_Extension_return_wit_2 : Strongest_Extension_return_wit_2.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1_pure : Strongest_Extension_partial_solve_wit_1_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1 : Strongest_Extension_partial_solve_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2_pure : Strongest_Extension_partial_solve_wit_2_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2 : Strongest_Extension_partial_solve_wit_2.
Axiom proof_of_Strongest_Extension_partial_solve_wit_3_pure : Strongest_Extension_partial_solve_wit_3_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_3 : Strongest_Extension_partial_solve_wit_3.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4_pure : Strongest_Extension_partial_solve_wit_4_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4 : Strongest_Extension_partial_solve_wit_4.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5_pure : Strongest_Extension_partial_solve_wit_5_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5 : Strongest_Extension_partial_solve_wit_5.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6_pure : Strongest_Extension_partial_solve_wit_6_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6 : Strongest_Extension_partial_solve_wit_6.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7 : Strongest_Extension_partial_solve_wit_7.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8_pure : Strongest_Extension_partial_solve_wit_8_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8 : Strongest_Extension_partial_solve_wit_8.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9 : Strongest_Extension_partial_solve_wit_9.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10_pure : Strongest_Extension_partial_solve_wit_10_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10 : Strongest_Extension_partial_solve_wit_10.
Axiom proof_of_Strongest_Extension_partial_solve_wit_11 : Strongest_Extension_partial_solve_wit_11.
Axiom proof_of_Strongest_Extension_partial_solve_wit_12 : Strongest_Extension_partial_solve_wit_12.
Axiom proof_of_Strongest_Extension_partial_solve_wit_13_pure : Strongest_Extension_partial_solve_wit_13_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_13 : Strongest_Extension_partial_solve_wit_13.
Axiom proof_of_Strongest_Extension_partial_solve_wit_14_pure : Strongest_Extension_partial_solve_wit_14_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_14 : Strongest_Extension_partial_solve_wit_14.
Axiom proof_of_Strongest_Extension_partial_solve_wit_15 : Strongest_Extension_partial_solve_wit_15.
Axiom proof_of_Strongest_Extension_partial_solve_wit_16 : Strongest_Extension_partial_solve_wit_16.

End VC_Correct.
