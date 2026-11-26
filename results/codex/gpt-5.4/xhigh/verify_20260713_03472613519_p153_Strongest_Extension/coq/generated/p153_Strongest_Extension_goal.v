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
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j < n)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= chr)) (PreH9 : (chr <= 127)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_5 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 65)) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_6 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_7 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_8 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_9 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_10 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 65)) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= chr)) (PreH10 : (chr <= 127)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_11 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_12 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_13 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_14 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_14_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_14_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_15 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_16 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_17 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_18 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_19 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_20 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_21 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_22 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_23 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_24 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_25 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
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

Definition extension_strength_entail_wit_2_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) <= 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= chr)) (PreH14 : (chr <= 127)) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_1_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) <= 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= chr)) (PreH14 : (chr <= 127)) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
.

Definition extension_strength_entail_wit_2_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) > 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= chr)) (PreH14 : (chr <= 127)) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_2_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) > 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= chr)) (PreH14 : (chr <= 127)) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_2_2_split_goal_2 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) > 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= chr)) (PreH14 : (chr <= 127)) (PreH15 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ ((Znth j (c_string (str)) 0) <= 127) ”
.

Definition extension_strength_entail_wit_2_3 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) <= 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_3_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) <= 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
.

Definition extension_strength_entail_wit_2_4 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_4_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (0 <= chr)) (PreH13 : (chr <= 127)) (PreH14 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_2_5 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= chr)) (PreH11 : (chr <= 127)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ” 
  &&  “ ((Znth j (c_string (str)) 0) <= 127) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) < 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ” 
  &&  “ (0 <= (Znth j (c_string (str)) 0)) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_5_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) < 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_2_5_split_goal_2 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) < 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (0 <= chr)) (PreH12 : (chr <= 127)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (0 <= (Znth j (c_string (str)) 0)) ”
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
  ((( &( "i" ) )) # Int  |-> 0)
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

Definition Strongest_Extension_safety_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (cur = 0)) (PreH15 : (max = 0)) (PreH16 : (strength = 0)) (PreH17 : (best_idx = 0)) (PreH18 : (i = 0)) ,
  (store_string strongest (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_13 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((retval + retval_2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_17 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
.

Definition Strongest_Extension_safety_wit_18 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_19 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= n2)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (all_ascii class_l )) (PreH14 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH15 : (n1 = (string_length (class_l)))) (PreH16 : ((Zlength (class_l)) = n1)) (PreH17 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH18 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH19 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) (PreH22 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH23 : (out <> 0)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_20 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_21 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_22 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
.

Definition Strongest_Extension_safety_wit_23 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_24 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_25 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_entail_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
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
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
).

Definition Strongest_Extension_entail_wit_1_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_entail_wit_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (cur = 0)) (PreH15 : (max = 0)) (PreH16 : (strength = 0)) (PreH17 : (best_idx = 0)) (PreH18 : (i = 0)) ,
  (store_string strongest (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (cur = 0)) (PreH15 : (max = 0)) (PreH16 : (strength = 0)) (PreH17 : (best_idx = 0)) (PreH18 : (i = 0)) ,
  (CharArray.full strongest ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_2_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (cur = 0)) (PreH15 : (max = 0)) (PreH16 : (strength = 0)) (PreH17 : (best_idx = 0)) (PreH18 : (i = 0)) ,
  (CharArray.full strongest ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
.

Definition Strongest_Extension_entail_wit_2_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (cur = 0)) (PreH15 : (max = 0)) (PreH16 : (strength = 0)) (PreH17 : (best_idx = 0)) (PreH18 : (i = 0)) ,
  (CharArray.full strongest ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_3 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
).

Definition Strongest_Extension_entail_wit_3_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (strongest: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_entail_wit_4_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (strongest: Z) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ ((-100) <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i retval ) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (strongest: Z) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ ((-100) <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i retval ) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_4_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (strongest: Z) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ ((-100) <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH16 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((-100) <= strength)) (PreH18 : (strength <= 100)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  EX (strongest: Z) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ ((-100) <= retval) ” 
  &&  “ (retval <= 100) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_5 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i <= extensions_size_pre)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (i: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (i >= extensions_size_pre)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 <= i)) (PreH11 : (i <= extensions_size_pre)) (PreH12 : ((-100) <= strength)) (PreH13 : (strength <= 100)) (PreH14 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (i = extensions_size_pre) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
).

Definition Strongest_Extension_entail_wit_6 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = retval) ” 
  &&  “ (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval_2) ” 
  &&  “ (((retval + retval_2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval_2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
) \/
(
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval_2) ” 
  &&  “ ((Zlength (class_l)) = retval) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii class_l ) ”
  &&  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full row_ptr retval_2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
).

Definition Strongest_Extension_entail_wit_6_split_goal_1 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = retval_2) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_2 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ ((Zlength (class_l)) = retval) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_3 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_4 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  “ (all_ascii class_l ) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_spatial := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH3 : (retval = (string_length (class_l)))) (PreH4 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= ((string_length (class_l)) + 1 ))) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : ((-100) <= strength)) (PreH17 : (strength <= 100)) (PreH18 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval_3 ((retval + retval_2 ) + 2 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  (CharArray.full class_name_pre retval class_l )
  **  (((class_name_pre + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full row_ptr retval_2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval_2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full retval_3 retval )
  **  (CharArray.undef_seg retval_3 retval ((retval + retval_2 ) + 2 ) )
.

Definition Strongest_Extension_entail_wit_7 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full strongest (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
) \/
(
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest n2 0 (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n2 (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 = (Znth n1 (app (class_l) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ ((app (class_l) ((cons (46) ((@nil Z))))) = (output_payload_153 (class_l) ((@nil Z)))) ”
  &&  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
).

Definition Strongest_Extension_entail_wit_7_split_goal_1 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest n2 0 (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n2 (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) 0)) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_2 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest n2 0 (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 = (Znth n1 (app (class_l) ((cons (0) ((@nil Z))))) 0)) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_3 := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest n2 0 (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ ((app (class_l) ((cons (46) ((@nil Z))))) = (output_payload_153 (class_l) ((@nil Z)))) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_spatial := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n1)) (PreH2 : (retval = out)) (PreH3 : (0 <= n2)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.missing_i class_name_pre n1 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.missing_i strongest n2 0 (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
|--
  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_return_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= n2)) (PreH2 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= n1)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (all_ascii class_l )) (PreH16 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : ((Zlength (class_l)) = n1)) (PreH19 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH20 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH21 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH22 : ((-100) <= strength)) (PreH23 : (strength <= 100)) (PreH24 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH25 : (out <> 0)) ,
  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + n2 ) + 1 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= n1)) (PreH6 : (0 < extensions_size_pre)) (PreH7 : (extensions_size_pre <= 100)) (PreH8 : (valid_string class_l )) (PreH9 : ((string_length (class_l)) <= 100)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH15 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH16 : (all_ascii class_l )) (PreH17 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH18 : (n1 = (string_length (class_l)))) (PreH19 : ((Zlength (class_l)) = n1)) (PreH20 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH21 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH22 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH23 : ((-100) <= strength)) (PreH24 : (strength <= 100)) (PreH25 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH26 : (out <> 0)) ,
  (CharArray.full class_name_pre (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (CharArray.full out ((string_length (out_l)) + 1 ) (c_string (out_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_partial_solve_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth 0 rows __default__List_Z)))) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ”
  &&  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_2_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
  **  (store_string strongest (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_2_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (strongest: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
  **  (store_string strongest (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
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
  &&  (store_string strongest (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest rows )
  **  ((extensions_pre) # Ptr  |-> strongest)
.

Definition Strongest_Extension_partial_solve_wit_2 := Strongest_Extension_partial_solve_wit_2_pure -> Strongest_Extension_partial_solve_wit_2_aux.

Definition Strongest_Extension_partial_solve_wit_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (i: Z)  __default__List_Z (PreH1 : (i < extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i <= extensions_size_pre)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= extensions_size_pre) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_4_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (1 <= i)) (PreH9 : (i < extensions_size_pre)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_4_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (strength: Z) (max: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (1 <= i)) (PreH9 : (i < extensions_size_pre)) (PreH10 : (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((-100) <= strength)) (PreH14 : (strength <= 100)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string cur (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition Strongest_Extension_partial_solve_wit_4 := Strongest_Extension_partial_solve_wit_4_pure -> Strongest_Extension_partial_solve_wit_4_aux.

Definition Strongest_Extension_partial_solve_wit_5_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_5_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((-100) <= strength)) (PreH12 : (strength <= 100)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_5 := Strongest_Extension_partial_solve_wit_5_pure -> Strongest_Extension_partial_solve_wit_5_aux.

Definition Strongest_Extension_partial_solve_wit_6_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : ((-100) <= strength)) (PreH15 : (strength <= 100)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_6_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : ((-100) <= strength)) (PreH15 : (strength <= 100)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_6 := Strongest_Extension_partial_solve_wit_6_pure -> Strongest_Extension_partial_solve_wit_6_aux.

Definition Strongest_Extension_partial_solve_wit_7_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((retval + retval_2 ) + 2 ) > 0) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (extensions_size_pre <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max >= INT_MIN)) (PreH8 : (extensions_size_pre >= INT_MIN)) (PreH9 : (strength >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (retval = (string_length (class_l)))) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (valid_string class_l )) (PreH20 : ((string_length (class_l)) <= 100)) (PreH21 : (rows_well_formed_153 rows extensions_size_pre )) (PreH22 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH23 : (problem_153_pre_z class_l rows )) (PreH24 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH25 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH26 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH27 : ((-100) <= strength)) (PreH28 : (strength <= 100)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) > 0) ”
).

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (cur: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (extensions_size_pre <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max >= INT_MIN)) (PreH8 : (extensions_size_pre >= INT_MIN)) (PreH9 : (strength >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (retval = (string_length (class_l)))) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (valid_string class_l )) (PreH20 : ((string_length (class_l)) <= 100)) (PreH21 : (rows_well_formed_153 rows extensions_size_pre )) (PreH22 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH23 : (problem_153_pre_z class_l rows )) (PreH24 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH25 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH26 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH27 : ((-100) <= strength)) (PreH28 : (strength <= 100)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) > 0) ”
.

Definition Strongest_Extension_partial_solve_wit_7_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z) (best_idx: Z) (strength: Z) (max: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH14 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((-100) <= strength)) (PreH16 : (strength <= 100)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (((retval + retval_2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((retval + retval_2 ) + 2 ) > 0) ” 
  &&  “ (retval_2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_partial_solve_wit_7 := Strongest_Extension_partial_solve_wit_7_pure -> Strongest_Extension_partial_solve_wit_7_aux.

Definition Strongest_Extension_partial_solve_wit_8_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ”
.

Definition Strongest_Extension_partial_solve_wit_8_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full out n1 )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_partial_solve_wit_8 := Strongest_Extension_partial_solve_wit_8_pure -> Strongest_Extension_partial_solve_wit_8_aux.

Definition Strongest_Extension_partial_solve_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= n2)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (all_ascii class_l )) (PreH14 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH15 : (n1 = (string_length (class_l)))) (PreH16 : ((Zlength (class_l)) = n1)) (PreH17 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH18 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH19 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH20 : ((-100) <= strength)) (PreH21 : (strength <= 100)) (PreH22 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH23 : (out <> 0)) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= n1) ” 
  &&  “ (retval = out) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
.

Definition Strongest_Extension_partial_solve_wit_10_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (cur: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_partial_solve_wit_10_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH10 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (all_ascii class_l )) (PreH12 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : ((Zlength (class_l)) = n1)) (PreH15 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH16 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH17 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH18 : ((-100) <= strength)) (PreH19 : (strength <= 100)) (PreH20 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH21 : (out <> 0)) ,
  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ (0 <= (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
.

Definition Strongest_Extension_partial_solve_wit_10 := Strongest_Extension_partial_solve_wit_10_pure -> Strongest_Extension_partial_solve_wit_10_aux.

Definition Strongest_Extension_partial_solve_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (n1: Z) (n2: Z) (strongest: Z) (strength: Z) (max: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100)) (PreH13 : ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX)) (PreH14 : (all_ascii class_l )) (PreH15 : (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )) (PreH16 : (n1 = (string_length (class_l)))) (PreH17 : ((Zlength (class_l)) = n1)) (PreH18 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH19 : ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2)) (PreH20 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH21 : ((-100) <= strength)) (PreH22 : (strength <= 100)) (PreH23 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) (PreH24 : (out <> 0)) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
  **  (CharArray.undef_seg out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
|--
  “ (0 <= n2) ” 
  &&  “ (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ ((-100) <= strength) ” 
  &&  “ (strength <= 100) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (((class_name_pre + (n1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest)
  **  (((strongest + (n2 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out (n1 + 1 ) (output_payload_153 (class_l) ((@nil Z))) )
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
Axiom proof_of_extension_strength_entail_wit_2_1 : extension_strength_entail_wit_2_1.
Axiom proof_of_extension_strength_entail_wit_2_2 : extension_strength_entail_wit_2_2.
Axiom proof_of_extension_strength_entail_wit_2_3 : extension_strength_entail_wit_2_3.
Axiom proof_of_extension_strength_entail_wit_2_4 : extension_strength_entail_wit_2_4.
Axiom proof_of_extension_strength_entail_wit_2_5 : extension_strength_entail_wit_2_5.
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
Axiom proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Axiom proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Axiom proof_of_Strongest_Extension_entail_wit_3 : Strongest_Extension_entail_wit_3.
Axiom proof_of_Strongest_Extension_entail_wit_4_1 : Strongest_Extension_entail_wit_4_1.
Axiom proof_of_Strongest_Extension_entail_wit_4_2 : Strongest_Extension_entail_wit_4_2.
Axiom proof_of_Strongest_Extension_entail_wit_5 : Strongest_Extension_entail_wit_5.
Axiom proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Axiom proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Axiom proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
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
Axiom proof_of_Strongest_Extension_partial_solve_wit_8_pure : Strongest_Extension_partial_solve_wit_8_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8 : Strongest_Extension_partial_solve_wit_8.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9 : Strongest_Extension_partial_solve_wit_9.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10_pure : Strongest_Extension_partial_solve_wit_10_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10 : Strongest_Extension_partial_solve_wit_10.
Axiom proof_of_Strongest_Extension_partial_solve_wit_11 : Strongest_Extension_partial_solve_wit_11.

End VC_Correct.
