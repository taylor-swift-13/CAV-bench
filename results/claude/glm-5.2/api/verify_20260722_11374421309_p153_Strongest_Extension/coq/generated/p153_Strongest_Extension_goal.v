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
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (j < n)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_5 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 65)) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_6 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_7 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_8 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_9 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_10 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 65)) (PreH2 : (j < n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_11 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_12 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_13 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_14 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_14_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_14_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_15 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_16 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_17 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_18 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_19 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_20 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_21 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_22 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_23 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_24 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_25 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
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
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) <= 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_1_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) <= 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
.

Definition extension_strength_entail_wit_2_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) > 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_2_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) > 122)) (PreH3 : ((Znth j (c_string (str)) 0) >= 97)) (PreH4 : ((Znth j (c_string (str)) 0) > 90)) (PreH5 : ((Znth j (c_string (str)) 0) >= 65)) (PreH6 : (j < n)) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) <= 100)) (PreH9 : ((string_length (str)) < INT_MAX)) (PreH10 : (n = (string_length (str)))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_2_3 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) <= 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_3_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) <= 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
.

Definition extension_strength_entail_wit_2_4 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_4_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (valid_string str )) (PreH7 : ((string_length (str)) <= 100)) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (n = (string_length (str)))) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_entail_wit_2_5 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (valid_string str )) (PreH5 : ((string_length (str)) <= 100)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (n = (string_length (str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) <= 100) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (n = (string_length (str))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) < 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  emp
).

Definition extension_strength_entail_wit_2_5_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : ((Znth j (c_string (str)) 0) < 97)) (PreH3 : ((Znth j (c_string (str)) 0) < 65)) (PreH4 : (j < n)) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) <= 100)) (PreH7 : ((string_length (str)) < INT_MAX)) (PreH8 : (n = (string_length (str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
.

Definition extension_strength_return_wit_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (j >= n)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) <= 100)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  emp
).

Definition extension_strength_return_wit_1_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (strength_scan_state_153 str j strength )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (strongest = 0)) (PreH9 : (cur = 0)) (PreH10 : (max = 0)) (PreH11 : (strength = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_8 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (store_string strongest_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (cur_v: Z) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (cur_v: Z) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (cur_v: Z) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (cur_v: Z) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_13 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_v: Z) (strength_v: Z) (strongest_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (i = extensions_size_pre)) (PreH9 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_v: Z) (strength_v: Z) (strongest_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (i = extensions_size_pre)) (PreH9 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_v: Z) (strength_v: Z) (strongest_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (i = extensions_size_pre)) (PreH9 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (((n1 + n2 ) + 2 ) > 0)) (PreH12 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH13 : (i = extensions_size_pre)) (PreH14 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_17 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (((n1 + n2 ) + 2 ) > 0)) (PreH12 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH13 : (i = extensions_size_pre)) (PreH14 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_18 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (((n1 + n2 ) + 2 ) > 0)) (PreH12 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH13 : (i = extensions_size_pre)) (PreH14 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_19 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_20 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_21 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_22 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
).

Definition Strongest_Extension_safety_wit_22_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (((n1 + n2 ) + 1 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_22_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((INT_MIN) <= ((n1 + n2 ) + 1 )) ”
.

Definition Strongest_Extension_safety_wit_23 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
).

Definition Strongest_Extension_safety_wit_23_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((n1 + n2 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_23_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_24 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_25 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_entail_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strongest = 0)) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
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
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strongest = 0)) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
).

Definition Strongest_Extension_entail_wit_2_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strongest = 0)) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
  **  ((extensions_pre) # Ptr  |-> row_ptr)
.

Definition Strongest_Extension_entail_wit_3 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (store_string strongest_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (cur = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_3_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
.

Definition Strongest_Extension_entail_wit_3_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (cur = 0)) (PreH12 : (max = 0)) (PreH13 : (strength = 0)) (PreH14 : (best_idx = 0)) (PreH15 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_4 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (strength: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (cur = 0)) (PreH9 : (strength = 0)) (PreH10 : (best_idx = 0)) (PreH11 : (i = 1)) (PreH12 : (max = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH13 : (best_prefix_state_153 rows 1 best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (strength: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (cur = 0)) (PreH10 : (strength = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 1)) (PreH13 : (max = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH14 : (best_prefix_state_153 rows 1 best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_4_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur: Z) (strength: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (cur = 0)) (PreH10 : (strength = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 1)) (PreH13 : (max = (extension_strength_z ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))))) (PreH14 : (best_prefix_state_153 rows 1 best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows i best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_5 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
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
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
).

Definition Strongest_Extension_entail_wit_5_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition Strongest_Extension_entail_wit_5_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i <= extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_entail_wit_6 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string cur_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_6_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_entail_wit_7_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength > max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i strength ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (strength > max)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows (i + 1 ) i strength ) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_7_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (strength > max)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows (i + 1 ) i strength ) ”
.

Definition Strongest_Extension_entail_wit_7_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (strength <= max)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (1 <= i)) (PreH11 : (i < extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (strength <= max)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_7_2_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strength: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (strength <= max)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (strength = (extension_strength_z ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (1 <= i)) (PreH12 : (i < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_8 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i <= extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (i >= extensions_size_pre)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 <= i)) (PreH11 : (i <= extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_8_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (i >= extensions_size_pre)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 <= i)) (PreH11 : (i <= extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_8_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (i >= extensions_size_pre)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 <= i)) (PreH11 : (i <= extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (best_idx < extensions_size_pre) ”
.

Definition Strongest_Extension_entail_wit_8_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (i >= extensions_size_pre)) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 <= i)) (PreH11 : (i <= extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (0 <= best_idx) ”
.

Definition Strongest_Extension_entail_wit_9 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = extensions_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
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
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = extensions_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
).

Definition Strongest_Extension_entail_wit_9_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = extensions_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition Strongest_Extension_entail_wit_9_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = extensions_size_pre)) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
.

Definition Strongest_Extension_entail_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (i = extensions_size_pre)) (PreH9 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
.

Definition Strongest_Extension_entail_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = 0)) (PreH13 : (n2 = 0)) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out = 0) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
.

Definition Strongest_Extension_entail_wit_12 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = 0)) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out = 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (((n1 + retval ) + 2 ) > 0) ” 
  &&  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = 0)) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  TT && emp 
|--
  “ (((n1 + retval ) + 2 ) < INT_MAX) ” 
  &&  “ (((n1 + retval ) + 2 ) > 0) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_12_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = 0)) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  TT && emp 
|--
  “ (((n1 + retval ) + 2 ) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_12_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = 0)) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  TT && emp 
|--
  “ (((n1 + retval ) + 2 ) > 0) ”
.

Definition Strongest_Extension_entail_wit_13 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (((n1 + n2 ) + 2 ) > 0)) (PreH15 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH16 : (i = extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
) \/
(
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (((n1 + n2 ) + 2 ) > 0)) (PreH15 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH16 : (i = extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
).

Definition Strongest_Extension_entail_wit_13_split_goal_spatial := 
forall (extensions_size_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out = 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (((n1 + n2 ) + 2 ) > 0)) (PreH15 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH16 : (i = extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  (CharArray.undef_full retval n1 )
  **  (CharArray.undef_seg retval n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_entail_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (retval: Z) (PreH1 : (retval = out)) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_entail_wit_15 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= n1)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (out <> 0)) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH15 : (i = extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
).

Definition Strongest_Extension_entail_wit_15_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= n1)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (out <> 0)) (PreH13 : (n1 = (string_length (class_l)))) (PreH14 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH15 : (i = extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out (n1 + 1 ) (app (class_l) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
|--
  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
.

Definition Strongest_Extension_entail_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (retval: Z) (PreH1 : (retval = (out + ((n1 + 1 ) * sizeof(CHAR) ) ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_entail_wit_17 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= n2)) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_seg out (((n1 + n2 ) + 1 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  EX (out_l: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (out_l = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string out out_l )
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= n2)) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full out ((string_length ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) + 1 ) (c_string ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_entail_wit_17_split_goal_spatial := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= n2)) (PreH3 : (0 <= n1)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (out <> 0)) (PreH12 : (n1 = (string_length (class_l)))) (PreH13 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full out ((string_length ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) + 1 ) (c_string ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_return_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out_l_2: (@list Z)) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (out_l_2 = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH12 : (i = extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string out out_l_2 )
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (out_l_2: (@list Z)) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= ((string_length (out_l_2)) + 1 ))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (out <> 0)) (PreH11 : (n1 = (string_length (class_l)))) (PreH12 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH13 : (out_l_2 = (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH14 : (i = extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out ((string_length (out_l_2)) + 1 ) (c_string (out_l_2)) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (CharArray.full out ((string_length (out_l)) + 1 ) (c_string (out_l)) )
).

Definition Strongest_Extension_partial_solve_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z)  __default__List_Z (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (strongest = 0)) (PreH9 : (cur = 0)) (PreH10 : (max = 0)) (PreH11 : (strength = 0)) (PreH12 : (best_idx = 0)) (PreH13 : (i = 0)) ,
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
  &&  “ (strongest = 0) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_2_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (cur = 0)) (PreH9 : (max = 0)) (PreH10 : (strength = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (max <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (strength >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (cur = 0)) (PreH21 : (max = 0)) (PreH22 : (strength = 0)) (PreH23 : (best_idx = 0)) (PreH24 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition Strongest_Extension_partial_solve_wit_2_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (max <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (strength >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (cur = 0)) (PreH21 : (max = 0)) (PreH22 : (strength = 0)) (PreH23 : (best_idx = 0)) (PreH24 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_partial_solve_wit_2_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (max <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (strength >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (cur = 0)) (PreH21 : (max = 0)) (PreH22 : (strength = 0)) (PreH23 : (best_idx = 0)) (PreH24 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_partial_solve_wit_2_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (strength <= INT_MAX)) (PreH4 : (max <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (strength >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (cur = 0)) (PreH21 : (max = 0)) (PreH22 : (strength = 0)) (PreH23 : (best_idx = 0)) (PreH24 : (i = 0)) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_2_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (cur = 0)) (PreH9 : (max = 0)) (PreH10 : (strength = 0)) (PreH11 : (best_idx = 0)) (PreH12 : (i = 0)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ”
  &&  (store_string strongest_ptr (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 strongest_ptr rows )
  **  ((extensions_pre) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_2 := Strongest_Extension_partial_solve_wit_2_pure -> Strongest_Extension_partial_solve_wit_2_aux.

Definition Strongest_Extension_partial_solve_wit_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (i: Z)  __default__List_Z (PreH1 : (i < extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i <= extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows i best_idx max )) ,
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
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_4_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (strength_v: Z) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (1 <= i)) (PreH9 : (i < extensions_size_pre)) (PreH10 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (strength_v: Z) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strength_v <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (max >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (strength_v >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (1 <= i)) (PreH21 : (i < extensions_size_pre)) (PreH22 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition Strongest_Extension_partial_solve_wit_4_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (strength_v: Z) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strength_v <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (max >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (strength_v >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (1 <= i)) (PreH21 : (i < extensions_size_pre)) (PreH22 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_partial_solve_wit_4_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (strength_v: Z) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strength_v <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (max >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (strength_v >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (1 <= i)) (PreH21 : (i < extensions_size_pre)) (PreH22 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_partial_solve_wit_4_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_v: Z) (strength_v: Z) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (strength_v <= INT_MAX)) (PreH5 : (extensions_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (max >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (strength_v >= INT_MIN)) (PreH10 : (extensions_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= ((string_length (class_l)) + 1 ))) (PreH13 : (0 < extensions_size_pre)) (PreH14 : (extensions_size_pre <= 100)) (PreH15 : (valid_string class_l )) (PreH16 : ((string_length (class_l)) <= 100)) (PreH17 : (rows_well_formed_153 rows extensions_size_pre )) (PreH18 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH19 : (problem_153_pre_z class_l rows )) (PreH20 : (1 <= i)) (PreH21 : (i < extensions_size_pre)) (PreH22 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharArray.full cur_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_4_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_ptr: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (1 <= i)) (PreH9 : (i < extensions_size_pre)) (PreH10 : (best_prefix_state_153 rows i best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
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
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (store_string cur_ptr (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i cur_ptr rows )
  **  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
.

Definition Strongest_Extension_partial_solve_wit_4 := Strongest_Extension_partial_solve_wit_4_pure -> Strongest_Extension_partial_solve_wit_4_aux.

Definition Strongest_Extension_partial_solve_wit_5 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (i: Z) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (i = extensions_size_pre)) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_6_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_6_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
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
  &&  “ (out = 0) ” 
  &&  “ (n1 = 0) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_6 := Strongest_Extension_partial_solve_wit_6_pure -> Strongest_Extension_partial_solve_wit_6_aux.

Definition Strongest_Extension_partial_solve_wit_7_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = 0)) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (valid_string class_l )) (PreH20 : ((string_length (class_l)) <= 100)) (PreH21 : (rows_well_formed_153 rows extensions_size_pre )) (PreH22 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH23 : (problem_153_pre_z class_l rows )) (PreH24 : (out = 0)) (PreH25 : (n1 = (string_length (class_l)))) (PreH26 : (n2 = 0)) (PreH27 : (i = extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (valid_string class_l )) (PreH20 : ((string_length (class_l)) <= 100)) (PreH21 : (rows_well_formed_153 rows extensions_size_pre )) (PreH22 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH23 : (problem_153_pre_z class_l rows )) (PreH24 : (out = 0)) (PreH25 : (n1 = (string_length (class_l)))) (PreH26 : (n2 = 0)) (PreH27 : (i = extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (max <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (max >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= ((string_length (class_l)) + 1 ))) (PreH17 : (0 < extensions_size_pre)) (PreH18 : (extensions_size_pre <= 100)) (PreH19 : (valid_string class_l )) (PreH20 : ((string_length (class_l)) <= 100)) (PreH21 : (rows_well_formed_153 rows extensions_size_pre )) (PreH22 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH23 : (problem_153_pre_z class_l rows )) (PreH24 : (out = 0)) (PreH25 : (n1 = (string_length (class_l)))) (PreH26 : (n2 = 0)) (PreH27 : (i = extensions_size_pre)) (PreH28 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_7_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (i: Z) (max: Z) (best_idx: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = 0)) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out = 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_7 := Strongest_Extension_partial_solve_wit_7_pure -> Strongest_Extension_partial_solve_wit_7_aux.

Definition Strongest_Extension_partial_solve_wit_8_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (((n1 + n2 ) + 2 ) > 0)) (PreH12 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH13 : (i = extensions_size_pre)) (PreH14 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_8_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out = 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (((n1 + n2 ) + 2 ) > 0)) (PreH12 : (((n1 + n2 ) + 2 ) < INT_MAX)) (PreH13 : (i = extensions_size_pre)) (PreH14 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out = 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_8 := Strongest_Extension_partial_solve_wit_8_pure -> Strongest_Extension_partial_solve_wit_8_aux.

Definition Strongest_Extension_partial_solve_wit_9_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ (all_ascii class_l ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (all_ascii class_l ) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = n1) ”
).

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (all_ascii class_l ) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength (class_l)) = (string_length (class_l))) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength (class_l)) = n1) ”
.

Definition Strongest_Extension_partial_solve_wit_9_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.undef_full out n1 )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength (class_l)) = n1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ (0 <= (string_length (class_l))) ” 
  &&  “ ((Zlength (class_l)) = (string_length (class_l))) ” 
  &&  “ (all_ascii class_l ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.undef_full out n1 )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_9 := Strongest_Extension_partial_solve_wit_9_pure -> Strongest_Extension_partial_solve_wit_9_aux.

Definition Strongest_Extension_partial_solve_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out n1 class_l )
  **  (CharArray.undef_seg out n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (store_string strongest_ptr (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 <= ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 n1 ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  (CharArray.full out n1 class_l )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_11_pure := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ”
).

Definition Strongest_Extension_partial_solve_wit_11_pure_split_goal_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_partial_solve_wit_11_pure_split_goal_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_partial_solve_wit_11_pure_split_goal_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_11_pure_split_goal_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (n2 < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_11_pure_split_goal_5 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (cur_v: Z) (strength_v: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (max <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size_pre <= INT_MAX)) (PreH8 : (max >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (best_idx >= INT_MIN)) (PreH11 : (n2 >= INT_MIN)) (PreH12 : (n1 >= INT_MIN)) (PreH13 : (strength_v >= INT_MIN)) (PreH14 : (extensions_size_pre >= INT_MIN)) (PreH15 : (0 <= n2)) (PreH16 : (0 <= 1)) (PreH17 : (0 <= n1)) (PreH18 : (0 < extensions_size_pre)) (PreH19 : (extensions_size_pre <= 100)) (PreH20 : (valid_string class_l )) (PreH21 : ((string_length (class_l)) <= 100)) (PreH22 : (rows_well_formed_153 rows extensions_size_pre )) (PreH23 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH24 : (problem_153_pre_z class_l rows )) (PreH25 : (out <> 0)) (PreH26 : (n1 = (string_length (class_l)))) (PreH27 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH28 : (i = extensions_size_pre)) (PreH29 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ”
.

Definition Strongest_Extension_partial_solve_wit_11_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = n2) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (n2 < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (all_ascii (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (CharArray.undef_full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
.

Definition Strongest_Extension_partial_solve_wit_11 := Strongest_Extension_partial_solve_wit_11_pure -> Strongest_Extension_partial_solve_wit_11_aux.

Definition Strongest_Extension_partial_solve_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest_ptr: Z) (out: Z) (n1: Z) (n2: Z) (best_idx: Z) (i: Z) (max: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : (rows_well_formed_153 rows extensions_size_pre )) (PreH6 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH7 : (problem_153_pre_z class_l rows )) (PreH8 : (out <> 0)) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) (PreH11 : (i = extensions_size_pre)) (PreH12 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
|--
  “ (0 <= 1) ” 
  &&  “ (0 <= n2) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ” 
  &&  “ (i = extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (((out + (((n1 + n2 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + n2 ) + 1 ) ((n1 + 1 ) + n2 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out n1 class_l )
  **  (((out + n1 )) # Char  |-> 46)
  **  (CharArray.full (out + ((n1 + 1 ) * sizeof(CHAR) ) ) n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full class_name_pre n1 class_l )
  **  (CharArray.full (class_name_pre + (n1 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full strongest_ptr n2 (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) )
  **  (CharArray.full (strongest_ptr + (n2 * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx strongest_ptr rows )
  **  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> strongest_ptr)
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
Axiom proof_of_Strongest_Extension_entail_wit_4 : Strongest_Extension_entail_wit_4.
Axiom proof_of_Strongest_Extension_entail_wit_5 : Strongest_Extension_entail_wit_5.
Axiom proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Axiom proof_of_Strongest_Extension_entail_wit_7_1 : Strongest_Extension_entail_wit_7_1.
Axiom proof_of_Strongest_Extension_entail_wit_7_2 : Strongest_Extension_entail_wit_7_2.
Axiom proof_of_Strongest_Extension_entail_wit_8 : Strongest_Extension_entail_wit_8.
Axiom proof_of_Strongest_Extension_entail_wit_9 : Strongest_Extension_entail_wit_9.
Axiom proof_of_Strongest_Extension_entail_wit_10 : Strongest_Extension_entail_wit_10.
Axiom proof_of_Strongest_Extension_entail_wit_11 : Strongest_Extension_entail_wit_11.
Axiom proof_of_Strongest_Extension_entail_wit_12 : Strongest_Extension_entail_wit_12.
Axiom proof_of_Strongest_Extension_entail_wit_13 : Strongest_Extension_entail_wit_13.
Axiom proof_of_Strongest_Extension_entail_wit_14 : Strongest_Extension_entail_wit_14.
Axiom proof_of_Strongest_Extension_entail_wit_15 : Strongest_Extension_entail_wit_15.
Axiom proof_of_Strongest_Extension_entail_wit_16 : Strongest_Extension_entail_wit_16.
Axiom proof_of_Strongest_Extension_entail_wit_17 : Strongest_Extension_entail_wit_17.
Axiom proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1 : Strongest_Extension_partial_solve_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2_pure : Strongest_Extension_partial_solve_wit_2_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2 : Strongest_Extension_partial_solve_wit_2.
Axiom proof_of_Strongest_Extension_partial_solve_wit_3 : Strongest_Extension_partial_solve_wit_3.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4_pure : Strongest_Extension_partial_solve_wit_4_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4 : Strongest_Extension_partial_solve_wit_4.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5 : Strongest_Extension_partial_solve_wit_5.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6_pure : Strongest_Extension_partial_solve_wit_6_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6 : Strongest_Extension_partial_solve_wit_6.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7 : Strongest_Extension_partial_solve_wit_7.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8_pure : Strongest_Extension_partial_solve_wit_8_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8 : Strongest_Extension_partial_solve_wit_8.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9 : Strongest_Extension_partial_solve_wit_9.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10 : Strongest_Extension_partial_solve_wit_10.
Axiom proof_of_Strongest_Extension_partial_solve_wit_11_pure : Strongest_Extension_partial_solve_wit_11_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_11 : Strongest_Extension_partial_solve_wit_11.
Axiom proof_of_Strongest_Extension_partial_solve_wit_12 : Strongest_Extension_partial_solve_wit_12.

End VC_Correct.
