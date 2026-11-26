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
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) <= 100)) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (0 <= chr)) (PreH8 : (chr <= 127)) (PreH9 : (chr = (Znth (j) (str) (0)))) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_5 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 65)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_6 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_7 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_8 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_9 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 90)) (PreH2 : (chr >= 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_10 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 65)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j < n)) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (chr = (Znth (j) (str) (0)))) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_11 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_12 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr < 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_13 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr >= 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_14 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_14_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_14_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_15 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_16 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_17 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_18 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_19 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_20 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_21 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_22 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_23 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_24 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_25 := 
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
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
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (retval = (string_length (str))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 127) ” 
  &&  “ (strength_scan_state_153 str 0 0 ) ”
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
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j < n)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str j strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) = (Znth (j) (str) (0))) ”
.

Definition extension_strength_entail_wit_2_split_goal_2 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) <= 127) ”
.

Definition extension_strength_entail_wit_2_split_goal_3 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string (str)) 0)) ”
.

Definition extension_strength_entail_wit_3_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr <= 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr <= 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (chr = (Znth (j) (str) (0)))) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_1_split_goal_1 := 
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr <= 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (chr = (Znth (j) (str) (0)))) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
.

Definition extension_strength_entail_wit_3_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr > 122)) (PreH2 : (chr >= 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr > 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (chr = (Znth (j) (str) (0)))) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_2_split_goal_1 := 
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr > 122)) (PreH3 : (chr >= 97)) (PreH4 : (chr > 90)) (PreH5 : (chr >= 65)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j < n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (chr = (Znth (j) (str) (0)))) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_3_3 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr <= 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr <= 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_3_split_goal_1 := 
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr <= 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
.

Definition extension_strength_entail_wit_3_4 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr > 90)) (PreH3 : (chr >= 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_4_split_goal_1 := 
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr > 90)) (PreH4 : (chr >= 65)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j < n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (chr = (Znth (j) (str) (0)))) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_3_5 := 
(
forall (s_pre: Z) (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (chr < 97)) (PreH2 : (chr < 65)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j < n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (chr = (Znth (j) (str) (0)))) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= chr) ” 
  &&  “ (chr <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr < 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_3_5_split_goal_1 := 
forall (str: (@list Z)) (n: Z) (j: Z) (chr: Z) (strength: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (chr < 97)) (PreH3 : (chr < 65)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j < n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (chr = (Znth (j) (str) (0)))) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_return_wit_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j >= n)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  emp
).

Definition extension_strength_return_wit_1_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest = 0)) (PreH4 : (cur = 0)) (PreH5 : (max = 0)) (PreH6 : (strength = 0)) (PreH7 : (best_idx = 0)) (PreH8 : (i = 0)) (PreH9 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH10 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH11 : (strongest_row = (c_string (strongest_l)))) (PreH12 : (valid_string class_l )) (PreH13 : ((string_length (class_l)) <= 100)) (PreH14 : (rows_well_formed_153 rows extensions_size_pre )) (PreH15 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH16 : (problem_153_pre_z class_l rows )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l)))) (PreH2 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH14 : (strongest_row = (c_string (strongest_l)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l )) (PreH21 : ((string_length (strongest_l)) <= 100)) (PreH22 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l)))) (PreH2 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH14 : (strongest_row = (c_string (strongest_l)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l )) (PreH21 : ((string_length (strongest_l)) <= 100)) (PreH22 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength_prev)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength_prev)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_13 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_17 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (strongest_l)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((retval + retval_2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_18 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (strongest_l)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
.

Definition Strongest_Extension_safety_wit_19 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (strongest_l)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_20 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_21 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_22 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_23 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) (PreH20 : (n1 = (string_length (class_l)))) (PreH21 : (n2 = (string_length (strongest_l)))) (PreH22 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
.

Definition Strongest_Extension_safety_wit_24 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) (PreH20 : (n1 = (string_length (class_l)))) (PreH21 : (n2 = (string_length (strongest_l)))) (PreH22 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_25 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) (PreH20 : (n1 = (string_length (class_l)))) (PreH21 : (n2 = (string_length (strongest_l)))) (PreH22 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_26 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) (PreH20 : (n1 = (string_length (class_l)))) (PreH21 : (n2 = (string_length (strongest_l)))) (PreH22 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_entail_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (strongest_ptr: Z)  (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (0) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  “ ((Znth (0) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l_2)))) (PreH2 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH14 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l_2 )) (PreH21 : ((string_length (strongest_l_2)) <= 100)) (PreH22 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l_2 )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < 1) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l_2)))) (PreH2 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH14 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l_2 )) (PreH21 : ((string_length (strongest_l_2)) <= 100)) (PreH22 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_2_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l_2)))) (PreH2 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH14 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l_2 )) (PreH21 : ((string_length (strongest_l_2)) <= 100)) (PreH22 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
.

Definition Strongest_Extension_entail_wit_2_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (strongest_l_2)))) (PreH2 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest = 0)) (PreH7 : (cur = 0)) (PreH8 : (max = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 0)) (PreH12 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH13 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH14 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (valid_string strongest_l_2 )) (PreH21 : ((string_length (strongest_l_2)) <= 100)) (PreH22 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_3 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (PreH1 : (i < extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= extensions_size_pre)) (PreH6 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH8 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l_2 )) (PreH15 : ((string_length (strongest_l_2)) <= 100)) (PreH16 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (cur_ptr: Z)  (cur_l: (@list Z))  (cur_row: (@list Z))  (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (cur_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (cur_l = (row_payload_z_153 (cur_row))) ” 
  &&  “ (cur_row = (c_string (cur_l))) ” 
  &&  “ (valid_string cur_l ) ” 
  &&  “ ((string_length (cur_l)) <= 100) ” 
  &&  “ ((string_length (cur_l)) < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_3_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_4 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row_2: (@list Z)) (cur_l_2: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (cur_l_2)))) (PreH2 : (0 <= ((string_length (cur_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH20 : (cur_l_2 = (row_payload_z_153 (cur_row_2)))) (PreH21 : (cur_row_2 = (c_string (cur_l_2)))) (PreH22 : (valid_string cur_l_2 )) (PreH23 : ((string_length (cur_l_2)) <= 100)) (PreH24 : ((string_length (cur_l_2)) < INT_MAX)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur_ptr cur_l_2 )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  EX (cur_l: (@list Z))  (cur_row: (@list Z))  (cur_prev: Z)  (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (cur_ptr = cur_prev) ” 
  &&  “ (cur_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (cur_l = (row_payload_z_153 (cur_row))) ” 
  &&  “ (cur_row = (c_string (cur_l))) ” 
  &&  “ (valid_string cur_l ) ” 
  &&  “ ((string_length (cur_l)) <= 100) ” 
  &&  “ ((string_length (cur_l)) < INT_MAX) ” 
  &&  “ (retval = (extension_strength_z (cur_l))) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row_2: (@list Z)) (cur_l_2: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (cur_l_2)))) (PreH2 : (0 <= ((string_length (cur_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH20 : (cur_l_2 = (row_payload_z_153 (cur_row_2)))) (PreH21 : (cur_row_2 = (c_string (cur_l_2)))) (PreH22 : (valid_string cur_l_2 )) (PreH23 : ((string_length (cur_l_2)) <= 100)) (PreH24 : ((string_length (cur_l_2)) < INT_MAX)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l_2)) + 1 ) (c_string (cur_l_2)) )
|--
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_4_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row_2: (@list Z)) (cur_l_2: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (cur_l_2)))) (PreH2 : (0 <= ((string_length (cur_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH20 : (cur_l_2 = (row_payload_z_153 (cur_row_2)))) (PreH21 : (cur_row_2 = (c_string (cur_l_2)))) (PreH22 : (valid_string cur_l_2 )) (PreH23 : ((string_length (cur_l_2)) <= 100)) (PreH24 : ((string_length (cur_l_2)) < INT_MAX)) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l_2)) + 1 ) (c_string (cur_l_2)) )
|--
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_5_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH8 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l_2 )) (PreH15 : ((string_length (strongest_l_2)) <= 100)) (PreH16 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i strength_prev ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev > max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (best_prefix_state_153 rows (i + 1 ) i strength_prev ) ”
  &&  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_5_1_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev > max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (best_prefix_state_153 rows (i + 1 ) i strength_prev ) ”
.

Definition Strongest_Extension_entail_wit_5_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev > max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_5_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (strength_prev <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < extensions_size_pre)) (PreH6 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH8 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l_2 )) (PreH15 : ((string_length (strongest_l_2)) <= 100)) (PreH16 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH17 : (cur_ptr = cur_prev)) (PreH18 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH20 : (cur_row = (c_string (cur_l)))) (PreH21 : (valid_string cur_l )) (PreH22 : ((string_length (cur_l)) <= 100)) (PreH23 : ((string_length (cur_l)) < INT_MAX)) (PreH24 : (strength_prev = (extension_strength_z (cur_l)))) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < i)) (PreH27 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev <= max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_5_2_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev <= max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_5_2_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 <= ((string_length (cur_l)) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (strength_prev <= max)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i < extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (cur_ptr = cur_prev)) (PreH20 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH21 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH22 : (cur_row = (c_string (cur_l)))) (PreH23 : (valid_string cur_l )) (PreH24 : ((string_length (cur_l)) <= 100)) (PreH25 : ((string_length (cur_l)) < INT_MAX)) (PreH26 : (strength_prev = (extension_strength_z (cur_l)))) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < i)) (PreH29 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length (cur_l)) + 1 ) (c_string (cur_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_6 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr strongest_l )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
).

Definition Strongest_Extension_entail_wit_6_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_5 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_6 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l_2: (@list Z)) (strongest_row_2: (@list Z)) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (i >= extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (1 <= i)) (PreH7 : (i <= extensions_size_pre)) (PreH8 : (strongest_row_2 = (Znth (0) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (0 <= best_idx)) (PreH20 : (best_idx < i)) (PreH21 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
.

Definition Strongest_Extension_entail_wit_7 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length (strongest_l_2)))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH19 : (valid_string strongest_l_2 )) (PreH20 : ((string_length (strongest_l_2)) <= 100)) (PreH21 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (retval_2 = (string_length (strongest_l))) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr retval_2 strongest_l )
  **  (((strongest_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
) \/
(
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length (strongest_l_2)))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH19 : (valid_string strongest_l_2 )) (PreH20 : ((string_length (strongest_l_2)) <= 100)) (PreH21 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full strongest_ptr retval_2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
).

Definition Strongest_Extension_entail_wit_7_split_goal_spatial := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length (strongest_l_2)))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length (strongest_l_2)) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH9 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH10 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH19 : (valid_string strongest_l_2 )) (PreH20 : ((string_length (strongest_l_2)) <= 100)) (PreH21 : ((string_length (strongest_l_2)) < INT_MAX)) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l_2)) + 1 ) (c_string (strongest_l_2)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full strongest_ptr retval_2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
.

Definition Strongest_Extension_entail_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= n2)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l_2 )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_entail_wit_9 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 <= n2)) (PreH2 : (0 <= n1)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.full strongest_ptr (n2 + 1 ) (app (strongest_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  EX (strongest_l: (@list Z))  (strongest_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
) \/
(
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 <= n2)) (PreH2 : (0 <= n1)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest_ptr n2 0 (n2 + 1 ) (app (strongest_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n2 (app (strongest_l_2) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 = (Znth n1 (app (class_l) ((cons (0) ((@nil Z))))) 0)) ”
  &&  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
).

Definition Strongest_Extension_entail_wit_9_split_goal_1 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 <= n2)) (PreH2 : (0 <= n1)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest_ptr n2 0 (n2 + 1 ) (app (strongest_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n2 (app (strongest_l_2) ((cons (0) ((@nil Z))))) 0)) ”
.

Definition Strongest_Extension_entail_wit_9_split_goal_2 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 <= n2)) (PreH2 : (0 <= n1)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest_ptr n2 0 (n2 + 1 ) (app (strongest_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n1 (app (class_l) ((cons (0) ((@nil Z))))) 0)) ”
.

Definition Strongest_Extension_entail_wit_9_split_goal_spatial := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row_2: (@list Z)) (strongest_l_2: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 <= n2)) (PreH2 : (0 <= n1)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (strongest_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (strongest_l_2 = (row_payload_z_153 (strongest_row_2)))) (PreH7 : (strongest_row_2 = (c_string (strongest_l_2)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH16 : (valid_string strongest_l_2 )) (PreH17 : ((string_length (strongest_l_2)) <= 100)) (PreH18 : ((string_length (strongest_l_2)) < INT_MAX)) (PreH19 : (n1 = (string_length (class_l)))) (PreH20 : (n2 = (string_length (strongest_l_2)))) (PreH21 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest_ptr n2 0 (n2 + 1 ) (app (strongest_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_return_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n2)) (PreH2 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= n1)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) (PreH21 : (n1 = (string_length (class_l)))) (PreH22 : (n2 = (string_length (strongest_l)))) (PreH23 : (out <> 0)) ,
  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest_ptr (n2 + 1 ) (app (strongest_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + n2 ) + 1 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= n1)) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH9 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH10 : (strongest_row = (c_string (strongest_l)))) (PreH11 : (valid_string class_l )) (PreH12 : ((string_length (class_l)) <= 100)) (PreH13 : (rows_well_formed_153 rows extensions_size_pre )) (PreH14 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH15 : (problem_153_pre_z class_l rows )) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH19 : (valid_string strongest_l )) (PreH20 : ((string_length (strongest_l)) <= 100)) (PreH21 : ((string_length (strongest_l)) < INT_MAX)) (PreH22 : (n1 = (string_length (class_l)))) (PreH23 : (n2 = (string_length (strongest_l)))) (PreH24 : (out <> 0)) ,
  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest_ptr (n2 + 1 ) (app (strongest_l) ((cons (0) ((@nil Z))))) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (CharArray.full out ((string_length (out_l)) + 1 ) (c_string (out_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_partial_solve_wit_1_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest = 0)) (PreH4 : (cur = 0)) (PreH5 : (max = 0)) (PreH6 : (strength = 0)) (PreH7 : (best_idx = 0)) (PreH8 : (i = 0)) (PreH9 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH10 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH11 : (strongest_row = (c_string (strongest_l)))) (PreH12 : (valid_string class_l )) (PreH13 : ((string_length (class_l)) <= 100)) (PreH14 : (rows_well_formed_153 rows extensions_size_pre )) (PreH15 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH16 : (problem_153_pre_z class_l rows )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_1_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest = 0)) (PreH4 : (cur = 0)) (PreH5 : (max = 0)) (PreH6 : (strength = 0)) (PreH7 : (best_idx = 0)) (PreH8 : (i = 0)) (PreH9 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH10 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH11 : (strongest_row = (c_string (strongest_l)))) (PreH12 : (valid_string class_l )) (PreH13 : ((string_length (class_l)) <= 100)) (PreH14 : (rows_well_formed_153 rows extensions_size_pre )) (PreH15 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH16 : (problem_153_pre_z class_l rows )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (strongest_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_1 := Strongest_Extension_partial_solve_wit_1_pure -> Strongest_Extension_partial_solve_wit_1_aux.

Definition Strongest_Extension_partial_solve_wit_2_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (1 <= i)) (PreH4 : (i < extensions_size_pre)) (PreH5 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH6 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH7 : (strongest_row = (c_string (strongest_l)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string strongest_l )) (PreH14 : ((string_length (strongest_l)) <= 100)) (PreH15 : ((string_length (strongest_l)) < INT_MAX)) (PreH16 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH17 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH18 : (cur_row = (c_string (cur_l)))) (PreH19 : (valid_string cur_l )) (PreH20 : ((string_length (cur_l)) <= 100)) (PreH21 : ((string_length (cur_l)) < INT_MAX)) (PreH22 : (0 <= best_idx)) (PreH23 : (best_idx < i)) (PreH24 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ (valid_string cur_l ) ” 
  &&  “ ((string_length (cur_l)) <= 100) ” 
  &&  “ ((string_length (cur_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_2_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_ptr: Z) (cur_row: (@list Z)) (cur_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (1 <= i)) (PreH4 : (i < extensions_size_pre)) (PreH5 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH6 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH7 : (strongest_row = (c_string (strongest_l)))) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string strongest_l )) (PreH14 : ((string_length (strongest_l)) <= 100)) (PreH15 : ((string_length (strongest_l)) < INT_MAX)) (PreH16 : (cur_row = (Znth (i) (rows) ((@nil Z))))) (PreH17 : (cur_l = (row_payload_z_153 (cur_row)))) (PreH18 : (cur_row = (c_string (cur_l)))) (PreH19 : (valid_string cur_l )) (PreH20 : ((string_length (cur_l)) <= 100)) (PreH21 : ((string_length (cur_l)) < INT_MAX)) (PreH22 : (0 <= best_idx)) (PreH23 : (best_idx < i)) (PreH24 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr cur_l )
|--
  “ (valid_string cur_l ) ” 
  &&  “ ((string_length (cur_l)) <= 100) ” 
  &&  “ ((string_length (cur_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (cur_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (cur_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (cur_l = (row_payload_z_153 (cur_row))) ” 
  &&  “ (cur_row = (c_string (cur_l))) ” 
  &&  “ (valid_string cur_l ) ” 
  &&  “ ((string_length (cur_l)) <= 100) ” 
  &&  “ ((string_length (cur_l)) < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string cur_ptr cur_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
.

Definition Strongest_Extension_partial_solve_wit_2 := Strongest_Extension_partial_solve_wit_2_pure -> Strongest_Extension_partial_solve_wit_2_aux.

Definition Strongest_Extension_partial_solve_wit_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (max: Z) (best_idx: Z) (strongest_l: (@list Z)) (strongest_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (i >= extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= extensions_size_pre)) (PreH6 : (strongest_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (i >= extensions_size_pre) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= extensions_size_pre) ” 
  &&  “ (strongest_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_4_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) ,
  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_4_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr strongest_l )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (strongest_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_4 := Strongest_Extension_partial_solve_wit_4_pure -> Strongest_Extension_partial_solve_wit_4_aux.

Definition Strongest_Extension_partial_solve_wit_5_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_5_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 <= ((string_length (strongest_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_5 := Strongest_Extension_partial_solve_wit_5_pure -> Strongest_Extension_partial_solve_wit_5_aux.

Definition Strongest_Extension_partial_solve_wit_6_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (strongest_l)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((retval + retval_2 ) + 2 ) > 0) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (strength_prev <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (extensions_size_pre <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max >= INT_MIN)) (PreH8 : (strength_prev >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_2 = (string_length (strongest_l)))) (PreH14 : (retval = (string_length (class_l)))) (PreH15 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH20 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH21 : (strongest_row = (c_string (strongest_l)))) (PreH22 : (valid_string class_l )) (PreH23 : ((string_length (class_l)) <= 100)) (PreH24 : (rows_well_formed_153 rows extensions_size_pre )) (PreH25 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH26 : (problem_153_pre_z class_l rows )) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH30 : (valid_string strongest_l )) (PreH31 : ((string_length (strongest_l)) <= 100)) (PreH32 : ((string_length (strongest_l)) < INT_MAX)) ,
  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) > 0) ”
).

Definition Strongest_Extension_partial_solve_wit_6_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (strength_prev <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (extensions_size_pre <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max >= INT_MIN)) (PreH8 : (strength_prev >= INT_MIN)) (PreH9 : (best_idx >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_2 = (string_length (strongest_l)))) (PreH14 : (retval = (string_length (class_l)))) (PreH15 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH20 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH21 : (strongest_row = (c_string (strongest_l)))) (PreH22 : (valid_string class_l )) (PreH23 : ((string_length (class_l)) <= 100)) (PreH24 : (rows_well_formed_153 rows extensions_size_pre )) (PreH25 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH26 : (problem_153_pre_z class_l rows )) (PreH27 : (0 <= best_idx)) (PreH28 : (best_idx < extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH30 : (valid_string strongest_l )) (PreH31 : ((string_length (strongest_l)) <= 100)) (PreH32 : ((string_length (strongest_l)) < INT_MAX)) ,
  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) > 0) ”
.

Definition Strongest_Extension_partial_solve_wit_6_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (strongest_l)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (strongest_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH9 : (strongest_row = (c_string (strongest_l)))) (PreH10 : (valid_string class_l )) (PreH11 : ((string_length (class_l)) <= 100)) (PreH12 : (rows_well_formed_153 rows extensions_size_pre )) (PreH13 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH14 : (problem_153_pre_z class_l rows )) (PreH15 : (0 <= best_idx)) (PreH16 : (best_idx < extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH18 : (valid_string strongest_l )) (PreH19 : ((string_length (strongest_l)) <= 100)) (PreH20 : ((string_length (strongest_l)) < INT_MAX)) ,
  (store_string strongest_ptr strongest_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((retval + retval_2 ) + 2 ) > 0) ” 
  &&  “ (retval_2 = (string_length (strongest_l))) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 <= ((string_length (strongest_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ”
  &&  (CharArray.full strongest_ptr ((string_length (strongest_l)) + 1 ) (c_string (strongest_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_6 := Strongest_Extension_partial_solve_wit_6_pure -> Strongest_Extension_partial_solve_wit_6_aux.

Definition Strongest_Extension_partial_solve_wit_7_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ (all_ascii class_l ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= n2)) (PreH14 : (0 <= n1)) (PreH15 : (0 < extensions_size_pre)) (PreH16 : (extensions_size_pre <= 100)) (PreH17 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH18 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH19 : (strongest_row = (c_string (strongest_l)))) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < extensions_size_pre)) (PreH27 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH28 : (valid_string strongest_l )) (PreH29 : ((string_length (strongest_l)) <= 100)) (PreH30 : ((string_length (strongest_l)) < INT_MAX)) (PreH31 : (n1 = (string_length (class_l)))) (PreH32 : (n2 = (string_length (strongest_l)))) (PreH33 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ”
).

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= n2)) (PreH14 : (0 <= n1)) (PreH15 : (0 < extensions_size_pre)) (PreH16 : (extensions_size_pre <= 100)) (PreH17 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH18 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH19 : (strongest_row = (c_string (strongest_l)))) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < extensions_size_pre)) (PreH27 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH28 : (valid_string strongest_l )) (PreH29 : ((string_length (strongest_l)) <= 100)) (PreH30 : ((string_length (strongest_l)) < INT_MAX)) (PreH31 : (n1 = (string_length (class_l)))) (PreH32 : (n2 = (string_length (strongest_l)))) (PreH33 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii class_l ) ”
.

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= n2)) (PreH14 : (0 <= n1)) (PreH15 : (0 < extensions_size_pre)) (PreH16 : (extensions_size_pre <= 100)) (PreH17 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH18 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH19 : (strongest_row = (c_string (strongest_l)))) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < extensions_size_pre)) (PreH27 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH28 : (valid_string strongest_l )) (PreH29 : ((string_length (strongest_l)) <= 100)) (PreH30 : ((string_length (strongest_l)) < INT_MAX)) (PreH31 : (n1 = (string_length (class_l)))) (PreH32 : (n2 = (string_length (strongest_l)))) (PreH33 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength (class_l)) = (string_length (class_l))) ”
.

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= n2)) (PreH14 : (0 <= n1)) (PreH15 : (0 < extensions_size_pre)) (PreH16 : (extensions_size_pre <= 100)) (PreH17 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH18 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH19 : (strongest_row = (c_string (strongest_l)))) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (0 <= best_idx)) (PreH26 : (best_idx < extensions_size_pre)) (PreH27 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH28 : (valid_string strongest_l )) (PreH29 : ((string_length (strongest_l)) <= 100)) (PreH30 : ((string_length (strongest_l)) < INT_MAX)) (PreH31 : (n1 = (string_length (class_l)))) (PreH32 : (n2 = (string_length (strongest_l)))) (PreH33 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength (class_l)) = n1) ”
.

Definition Strongest_Extension_partial_solve_wit_7_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full out n1 )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_partial_solve_wit_7 := Strongest_Extension_partial_solve_wit_7_pure -> Strongest_Extension_partial_solve_wit_7_aux.

Definition Strongest_Extension_partial_solve_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= n2) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
.

Definition Strongest_Extension_partial_solve_wit_9_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii strongest_l ) ” 
  &&  “ ((Zlength (strongest_l)) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= (string_length (strongest_l))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((c_string (strongest_l)))))) = (string_length (strongest_l))) ” 
  &&  “ (all_ascii (row_payload_z_153 ((c_string (strongest_l)))) ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= (n1 + 1 ))) (PreH14 : (0 <= n2)) (PreH15 : (0 <= n1)) (PreH16 : (0 < extensions_size_pre)) (PreH17 : (extensions_size_pre <= 100)) (PreH18 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH19 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH20 : (strongest_row = (c_string (strongest_l)))) (PreH21 : (valid_string class_l )) (PreH22 : ((string_length (class_l)) <= 100)) (PreH23 : (rows_well_formed_153 rows extensions_size_pre )) (PreH24 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH25 : (problem_153_pre_z class_l rows )) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH29 : (valid_string strongest_l )) (PreH30 : ((string_length (strongest_l)) <= 100)) (PreH31 : ((string_length (strongest_l)) < INT_MAX)) (PreH32 : (n1 = (string_length (class_l)))) (PreH33 : (n2 = (string_length (strongest_l)))) (PreH34 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii (row_payload_z_153 ((c_string (strongest_l)))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((c_string (strongest_l)))))) = (string_length (strongest_l))) ” 
  &&  “ ((Zlength (strongest_l)) = n2) ” 
  &&  “ (all_ascii strongest_l ) ”
).

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= (n1 + 1 ))) (PreH14 : (0 <= n2)) (PreH15 : (0 <= n1)) (PreH16 : (0 < extensions_size_pre)) (PreH17 : (extensions_size_pre <= 100)) (PreH18 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH19 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH20 : (strongest_row = (c_string (strongest_l)))) (PreH21 : (valid_string class_l )) (PreH22 : ((string_length (class_l)) <= 100)) (PreH23 : (rows_well_formed_153 rows extensions_size_pre )) (PreH24 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH25 : (problem_153_pre_z class_l rows )) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH29 : (valid_string strongest_l )) (PreH30 : ((string_length (strongest_l)) <= 100)) (PreH31 : ((string_length (strongest_l)) < INT_MAX)) (PreH32 : (n1 = (string_length (class_l)))) (PreH33 : (n2 = (string_length (strongest_l)))) (PreH34 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii (row_payload_z_153 ((c_string (strongest_l)))) ) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= (n1 + 1 ))) (PreH14 : (0 <= n2)) (PreH15 : (0 <= n1)) (PreH16 : (0 < extensions_size_pre)) (PreH17 : (extensions_size_pre <= 100)) (PreH18 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH19 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH20 : (strongest_row = (c_string (strongest_l)))) (PreH21 : (valid_string class_l )) (PreH22 : ((string_length (class_l)) <= 100)) (PreH23 : (rows_well_formed_153 rows extensions_size_pre )) (PreH24 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH25 : (problem_153_pre_z class_l rows )) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH29 : (valid_string strongest_l )) (PreH30 : ((string_length (strongest_l)) <= 100)) (PreH31 : ((string_length (strongest_l)) < INT_MAX)) (PreH32 : (n1 = (string_length (class_l)))) (PreH33 : (n2 = (string_length (strongest_l)))) (PreH34 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength ((row_payload_z_153 ((c_string (strongest_l)))))) = (string_length (strongest_l))) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= (n1 + 1 ))) (PreH14 : (0 <= n2)) (PreH15 : (0 <= n1)) (PreH16 : (0 < extensions_size_pre)) (PreH17 : (extensions_size_pre <= 100)) (PreH18 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH19 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH20 : (strongest_row = (c_string (strongest_l)))) (PreH21 : (valid_string class_l )) (PreH22 : ((string_length (class_l)) <= 100)) (PreH23 : (rows_well_formed_153 rows extensions_size_pre )) (PreH24 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH25 : (problem_153_pre_z class_l rows )) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH29 : (valid_string strongest_l )) (PreH30 : ((string_length (strongest_l)) <= 100)) (PreH31 : ((string_length (strongest_l)) < INT_MAX)) (PreH32 : (n1 = (string_length (class_l)))) (PreH33 : (n2 = (string_length (strongest_l)))) (PreH34 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((Zlength (strongest_l)) = n2) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (cur_prev: Z) (strength_prev: Z) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (max <= INT_MAX)) (PreH4 : (strength_prev <= INT_MAX)) (PreH5 : (best_idx <= INT_MAX)) (PreH6 : (extensions_size_pre <= INT_MAX)) (PreH7 : (n2 >= INT_MIN)) (PreH8 : (n1 >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (strength_prev >= INT_MIN)) (PreH11 : (best_idx >= INT_MIN)) (PreH12 : (extensions_size_pre >= INT_MIN)) (PreH13 : (0 <= (n1 + 1 ))) (PreH14 : (0 <= n2)) (PreH15 : (0 <= n1)) (PreH16 : (0 < extensions_size_pre)) (PreH17 : (extensions_size_pre <= 100)) (PreH18 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH19 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH20 : (strongest_row = (c_string (strongest_l)))) (PreH21 : (valid_string class_l )) (PreH22 : ((string_length (class_l)) <= 100)) (PreH23 : (rows_well_formed_153 rows extensions_size_pre )) (PreH24 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH25 : (problem_153_pre_z class_l rows )) (PreH26 : (0 <= best_idx)) (PreH27 : (best_idx < extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH29 : (valid_string strongest_l )) (PreH30 : ((string_length (strongest_l)) <= 100)) (PreH31 : ((string_length (strongest_l)) < INT_MAX)) (PreH32 : (n1 = (string_length (class_l)))) (PreH33 : (n2 = (string_length (strongest_l)))) (PreH34 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_prev)
  **  ((( &( "strength" ) )) # Int  |-> strength_prev)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii strongest_l ) ”
.

Definition Strongest_Extension_partial_solve_wit_9_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH5 : (strongest_row = (c_string (strongest_l)))) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH14 : (valid_string strongest_l )) (PreH15 : ((string_length (strongest_l)) <= 100)) (PreH16 : ((string_length (strongest_l)) < INT_MAX)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (string_length (strongest_l)))) (PreH19 : (out <> 0)) ,
  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii strongest_l ) ” 
  &&  “ ((Zlength (strongest_l)) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= (string_length (strongest_l))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((c_string (strongest_l)))))) = (string_length (strongest_l))) ” 
  &&  “ (all_ascii (row_payload_z_153 ((c_string (strongest_l)))) ) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_partial_solve_wit_9 := Strongest_Extension_partial_solve_wit_9_pure -> Strongest_Extension_partial_solve_wit_9_aux.

Definition Strongest_Extension_partial_solve_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (strongest_row: (@list Z)) (strongest_l: (@list Z)) (best_idx: Z) (max: Z) (n1: Z) (n2: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (strongest_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (strongest_l = (row_payload_z_153 (strongest_row)))) (PreH8 : (strongest_row = (c_string (strongest_l)))) (PreH9 : (valid_string class_l )) (PreH10 : ((string_length (class_l)) <= 100)) (PreH11 : (rows_well_formed_153 rows extensions_size_pre )) (PreH12 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH13 : (problem_153_pre_z class_l rows )) (PreH14 : (0 <= best_idx)) (PreH15 : (best_idx < extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH17 : (valid_string strongest_l )) (PreH18 : ((string_length (strongest_l)) <= 100)) (PreH19 : ((string_length (strongest_l)) < INT_MAX)) (PreH20 : (n1 = (string_length (class_l)))) (PreH21 : (n2 = (string_length (strongest_l)))) (PreH22 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= n2) ” 
  &&  “ (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (strongest_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (strongest_l = (row_payload_z_153 (strongest_row))) ” 
  &&  “ (strongest_row = (c_string (strongest_l))) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (valid_string strongest_l ) ” 
  &&  “ ((string_length (strongest_l)) <= 100) ” 
  &&  “ ((string_length (strongest_l)) < INT_MAX) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length (strongest_l))) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 strongest_l )
  **  (CharArray.full strongest_ptr n2 strongest_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (((strongest_ptr + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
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
Axiom proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Axiom proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Axiom proof_of_Strongest_Extension_entail_wit_3 : Strongest_Extension_entail_wit_3.
Axiom proof_of_Strongest_Extension_entail_wit_4 : Strongest_Extension_entail_wit_4.
Axiom proof_of_Strongest_Extension_entail_wit_5_1 : Strongest_Extension_entail_wit_5_1.
Axiom proof_of_Strongest_Extension_entail_wit_5_2 : Strongest_Extension_entail_wit_5_2.
Axiom proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Axiom proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Axiom proof_of_Strongest_Extension_entail_wit_8 : Strongest_Extension_entail_wit_8.
Axiom proof_of_Strongest_Extension_entail_wit_9 : Strongest_Extension_entail_wit_9.
Axiom proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1_pure : Strongest_Extension_partial_solve_wit_1_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1 : Strongest_Extension_partial_solve_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2_pure : Strongest_Extension_partial_solve_wit_2_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2 : Strongest_Extension_partial_solve_wit_2.
Axiom proof_of_Strongest_Extension_partial_solve_wit_3 : Strongest_Extension_partial_solve_wit_3.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4_pure : Strongest_Extension_partial_solve_wit_4_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4 : Strongest_Extension_partial_solve_wit_4.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5_pure : Strongest_Extension_partial_solve_wit_5_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5 : Strongest_Extension_partial_solve_wit_5.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6_pure : Strongest_Extension_partial_solve_wit_6_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6 : Strongest_Extension_partial_solve_wit_6.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7 : Strongest_Extension_partial_solve_wit_7.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8 : Strongest_Extension_partial_solve_wit_8.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9 : Strongest_Extension_partial_solve_wit_9.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10 : Strongest_Extension_partial_solve_wit_10.

End VC_Correct.
