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
Require Import SimpleC.EE.CAV.verify_20260712_14183519149_p153_Strongest_Extension.deps.p153_Strongest_Extension.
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
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j < n)) (PreH2 : (n = (string_length (str)))) (PreH3 : (0 < j)) (PreH4 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH5 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_5 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j < n)) (PreH2 : (n = (string_length (str)))) (PreH3 : (j = 0)) (PreH4 : (chr = 0)) (PreH5 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition extension_strength_safety_wit_6 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 65)) (PreH2 : (j < n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (0 < j)) (PreH5 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH6 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_7 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 65)) (PreH2 : (j < n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (j = 0)) (PreH5 : (chr = 0)) (PreH6 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition extension_strength_safety_wit_8 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_8_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_8_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_9 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_10 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength + 1 )) ”
).

Definition extension_strength_safety_wit_10_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength + 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_10_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength + 1 )) ”
.

Definition extension_strength_safety_wit_11 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_12 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_13 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_14 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_15 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 90)) (PreH2 : ((Znth j (c_string (str)) 0) >= 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_16 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 65)) (PreH2 : (j < n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (0 < j)) (PreH5 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH6 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_17 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 65)) (PreH2 : (j < n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (j = 0)) (PreH5 : (chr = 0)) (PreH6 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition extension_strength_safety_wit_18 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_19 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_20 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_21 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ False ”
.

Definition extension_strength_safety_wit_22 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_23 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) >= 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition extension_strength_safety_wit_24 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_24_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_24_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_25 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_26 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
) \/
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (strength - 1 )) ”
).

Definition extension_strength_safety_wit_26_split_goal_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((strength - 1 ) <= INT_MAX) ”
.

Definition extension_strength_safety_wit_26_split_goal_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((INT_MIN) <= (strength - 1 )) ”
.

Definition extension_strength_safety_wit_27 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_28 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_29 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_30 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_31 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength - 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_32 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_33 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_34 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_35 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_36 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_37 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_38 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_39 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> (strength + 1 ))
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_40 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_41 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_42 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_43 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_44 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_45 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_safety_wit_46 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition extension_strength_safety_wit_47 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "chr" ) )) # Int  |-> (Znth j (c_string (str)) 0))
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  (store_string s_pre str )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition extension_strength_entail_wit_1 := 
forall (s_pre: Z) (str: (@list Z)) (retval: Z) (PreH1 : (retval = (string_length (str)))) (PreH2 : (0 <= ((string_length (str)) + 1 ))) (PreH3 : (valid_string str )) (PreH4 : ((string_length (str)) <= 100)) (PreH5 : ((string_length (str)) < INT_MAX)) ,
  (store_string s_pre str )
|--
  (“ (retval = (string_length (str))) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 = (Znth ((0 - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str 0 0 ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (retval = (string_length (str))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (strength_scan_state_153 str 0 0 ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_1 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_2 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) <= 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength - 1 ) ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_3 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (0 < j)) (PreH8 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH9 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_4 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) > 122)) (PreH2 : ((Znth j (c_string (str)) 0) >= 97)) (PreH3 : ((Znth j (c_string (str)) 0) > 90)) (PreH4 : ((Znth j (c_string (str)) 0) >= 65)) (PreH5 : (j < n)) (PreH6 : (n = (string_length (str)))) (PreH7 : (j = 0)) (PreH8 : (chr = 0)) (PreH9 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_5 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_6 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) <= 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) (strength + 1 ) ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_7 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (0 < j)) (PreH7 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_8 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) > 90)) (PreH3 : ((Znth j (c_string (str)) 0) >= 65)) (PreH4 : (j < n)) (PreH5 : (n = (string_length (str)))) (PreH6 : (j = 0)) (PreH7 : (chr = 0)) (PreH8 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_9 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (0 < j)) (PreH6 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH7 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_entail_wit_2_10 := 
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : ((Znth j (c_string (str)) 0) < 97)) (PreH2 : ((Znth j (c_string (str)) 0) < 65)) (PreH3 : (j < n)) (PreH4 : (n = (string_length (str)))) (PreH5 : (j = 0)) (PreH6 : (chr = 0)) (PreH7 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  (“ (n = (string_length (str))) ” 
  &&  “ (0 < (j + 1 )) ” 
  &&  “ ((Znth j (c_string (str)) 0) = (Znth (((j + 1 ) - 1 )) (str) (0))) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
  ||
  (“ (n = (string_length (str))) ” 
  &&  “ ((j + 1 ) = 0) ” 
  &&  “ ((Znth j (c_string (str)) 0) = 0) ” 
  &&  “ (strength_scan_state_153 str (j + 1 ) strength ) ”
  &&  (store_string s_pre str ))
.

Definition extension_strength_return_wit_1 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j >= n)) (PreH2 : (n = (string_length (str)))) (PreH3 : (0 < j)) (PreH4 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH5 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (0 < j)) (PreH5 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH6 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  emp
).

Definition extension_strength_return_wit_1_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (0 < j)) (PreH5 : (chr = (Znth ((j - 1 )) (str) (0)))) (PreH6 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
.

Definition extension_strength_return_wit_2 := 
(
forall (s_pre: Z) (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (j >= n)) (PreH2 : (n = (string_length (str)))) (PreH3 : (j = 0)) (PreH4 : (chr = 0)) (PreH5 : (strength_scan_state_153 str j strength )) ,
  (store_string s_pre str )
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  (store_string s_pre str )
) \/
(
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (j = 0)) (PreH5 : (chr = 0)) (PreH6 : (strength_scan_state_153 str j strength )) ,
  TT && emp 
|--
  “ (strength = (extension_strength_z (str))) ”
  &&  emp
).

Definition extension_strength_return_wit_2_split_goal_1 := 
forall (str: (@list Z)) (strength: Z) (chr: Z) (j: Z) (n: Z) (PreH1 : (0 <= ((string_length (str)) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (n = (string_length (str)))) (PreH4 : (j = 0)) (PreH5 : (chr = 0)) (PreH6 : (strength_scan_state_153 str j strength )) ,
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
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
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
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (class_name: Z) (extensions_size: Z) (extensions: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (ext_l)))) (PreH2 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (cur = 0)) (PreH5 : (max = 0)) (PreH6 : (strength = 0)) (PreH7 : (best_idx = 0)) (PreH8 : (i = 0)) (PreH9 : (ext_row = (Znth (0) (rows) ((@nil Z))))) (PreH10 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH11 : (ext_row = (c_string (ext_l)))) (PreH12 : (valid_string ext_l )) (PreH13 : ((string_length (ext_l)) <= 100)) (PreH14 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string strongest ext_l )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_9 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (strongest_p: Z) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_p)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_10 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (strongest_p: Z) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_p)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_11 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (strongest_p: Z) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_p)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition Strongest_Extension_safety_wit_12 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (strongest_p: Z) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_p)
  **  ((( &( "strength" ) )) # Int  |-> retval)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_13 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_p: Z) (strength_v: Z) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_14 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_p: Z) (strength_v: Z) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_15 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_p: Z) (strength_v: Z) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |->_)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_16 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (cur_p: Z) (strength_v: Z) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n2" ) )) # Int  |-> 0)
  **  ((( &( "n1" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_17 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
).

Definition Strongest_Extension_safety_wit_17_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (((n1 + n2 ) + 2 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_17_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((INT_MIN) <= ((n1 + n2 ) + 2 )) ”
.

Definition Strongest_Extension_safety_wit_18 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((n1 + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + n2 )) ”
).

Definition Strongest_Extension_safety_wit_18_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((n1 + n2 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_18_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((INT_MIN) <= (n1 + n2 )) ”
.

Definition Strongest_Extension_safety_wit_19 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition Strongest_Extension_safety_wit_20 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (0 <= k)) (PreH10 : (k < n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons ((Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition Strongest_Extension_safety_wit_21 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (0 <= k)) (PreH10 : (k < n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons ((Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_22 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n1)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n1)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition Strongest_Extension_safety_wit_23 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (k >= n1)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 (ext_row)))) (PreH10 : (0 <= k)) (PreH11 : (k <= n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_safety_wit_24 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + 1 ) + k )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + 1 ) + k )) ”
).

Definition Strongest_Extension_safety_wit_24_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + k ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_24_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((n1 + 1 ) + k )) ”
.

Definition Strongest_Extension_safety_wit_25 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
).

Definition Strongest_Extension_safety_wit_25_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_25_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_26 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_27 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= ((n1 + 1 ) + k ))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 (ext_row)))) (PreH10 : (0 <= k)) (PreH11 : (k < n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l))))))) ((cons ((Znth k (app (ext_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + 1 ) + k ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition Strongest_Extension_safety_wit_28 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= ((n1 + 1 ) + k ))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 (ext_row)))) (PreH10 : (0 <= k)) (PreH11 : (k < n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l))))))) ((cons ((Znth k (app (ext_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + 1 ) + k ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_29 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + 1 ) + n2 )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + n2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n1 + 1 ) + n2 )) ”
).

Definition Strongest_Extension_safety_wit_29_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((n1 + 1 ) + n2 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_29_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((n1 + 1 ) + n2 )) ”
.

Definition Strongest_Extension_safety_wit_30 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n1 + 1 )) ”
).

Definition Strongest_Extension_safety_wit_30_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n1 + 1 ) <= INT_MAX) ”
.

Definition Strongest_Extension_safety_wit_30_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (n1 + 1 )) ”
.

Definition Strongest_Extension_safety_wit_31 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Strongest_Extension_safety_wit_32 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Strongest_Extension_entail_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (ext_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string row_ptr ext_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (0) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  “ ((Znth (0) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth 0 rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (0) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (class_name: Z) (extensions_size: Z) (extensions: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (extension_strength_z (ext_l)))) (PreH2 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (cur = 0)) (PreH5 : (max = 0)) (PreH6 : (strength = 0)) (PreH7 : (best_idx = 0)) (PreH8 : (i = 0)) (PreH9 : (ext_row = (Znth (0) (rows) ((@nil Z))))) (PreH10 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH11 : (ext_row = (c_string (ext_l)))) (PreH12 : (valid_string ext_l )) (PreH13 : ((string_length (ext_l)) <= 100)) (PreH14 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string strongest ext_l )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  (“ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (EX (prev_l: (@list Z))  (prev_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 < 1) ” 
  &&  “ (prev_row = (Znth ((1 - 1 )) (rows) ((@nil Z)))) ” 
  &&  “ (prev_l = (row_payload_z_153 (prev_row))) ” 
  &&  “ (strength = (extension_strength_z (prev_l))) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows 1 best_idx retval ) ”
  &&  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_3_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (ext_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string row_ptr ext_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_3_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_3_1_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_3_1_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_3_1_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_3_1_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (1 < i)) (PreH13 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH14 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH15 : (strength = (extension_strength_z (prev_l)))) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_3_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (ext_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string row_ptr ext_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_3_2_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_3_2_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_3_2_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_3_2_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_3_2_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < extensions_size_pre)) (PreH4 : (0 < extensions_size_pre)) (PreH5 : (extensions_size_pre <= 100)) (PreH6 : (valid_string class_l )) (PreH7 : ((string_length (class_l)) <= 100)) (PreH8 : ((string_length (class_l)) < INT_MAX)) (PreH9 : (rows_well_formed_153 rows extensions_size_pre )) (PreH10 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH11 : (problem_153_pre_z class_l rows )) (PreH12 : (i = 1)) (PreH13 : (cur = 0)) (PreH14 : (strength = 0)) (PreH15 : (1 <= i)) (PreH16 : (i <= extensions_size_pre)) (PreH17 : (best_prefix_state_153 rows i best_idx max )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_4_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval > max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (“ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ ((i + 1 ) = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i retval ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (EX (prev_l: (@list Z))  (prev_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 < (i + 1 )) ” 
  &&  “ (prev_row = (Znth (((i + 1 ) - 1 )) (rows) ((@nil Z)))) ” 
  &&  “ (prev_l = (row_payload_z_153 (prev_row))) ” 
  &&  “ (retval = (extension_strength_z (prev_l))) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) i retval ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_4_2 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (retval: Z) (PreH1 : (retval <= max)) (PreH2 : (retval = (extension_strength_z (ext_l)))) (PreH3 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 <= i)) (PreH14 : (i < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) (PreH16 : (0 <= i)) (PreH17 : (i < extensions_size_pre)) (PreH18 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH19 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH20 : (ext_row = (c_string (ext_l)))) (PreH21 : (valid_string ext_l )) (PreH22 : ((string_length (ext_l)) <= 100)) (PreH23 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  (“ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ ((i + 1 ) = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
  ||
  (EX (prev_l: (@list Z))  (prev_row: (@list Z)) ,
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 < (i + 1 )) ” 
  &&  “ (prev_row = (Znth (((i + 1 ) - 1 )) (rows) ((@nil Z)))) ” 
  &&  “ (prev_l = (row_payload_z_153 (prev_row))) ” 
  &&  “ (retval = (extension_strength_z (prev_l))) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows (i + 1 ) best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows ))
.

Definition Strongest_Extension_entail_wit_5_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 < i)) (PreH11 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH12 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH13 : (strength = (extension_strength_z (prev_l)))) (PreH14 : (1 <= i)) (PreH15 : (i <= extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 < i)) (PreH14 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH15 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH16 : (strength = (extension_strength_z (prev_l)))) (PreH17 : (1 <= i)) (PreH18 : (i <= extensions_size_pre)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_5_1_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 < i)) (PreH14 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH15 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH16 : (strength = (extension_strength_z (prev_l)))) (PreH17 : (1 <= i)) (PreH18 : (i <= extensions_size_pre)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_5_1_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 < i)) (PreH14 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH15 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH16 : (strength = (extension_strength_z (prev_l)))) (PreH17 : (1 <= i)) (PreH18 : (i <= extensions_size_pre)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_idx < extensions_size_pre) ”
.

Definition Strongest_Extension_entail_wit_5_1_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (1 < i)) (PreH14 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH15 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH16 : (strength = (extension_strength_z (prev_l)))) (PreH17 : (1 <= i)) (PreH18 : (i <= extensions_size_pre)) (PreH19 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= best_idx) ”
.

Definition Strongest_Extension_entail_wit_5_2 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (PreH1 : (i >= extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = 1)) (PreH11 : (cur = 0)) (PreH12 : (strength = 0)) (PreH13 : (1 <= i)) (PreH14 : (i <= extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
|--
  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (i = 1)) (PreH14 : (cur = 0)) (PreH15 : (strength = 0)) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (0 <= best_idx) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_5_2_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (i = 1)) (PreH14 : (cur = 0)) (PreH15 : (strength = 0)) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
.

Definition Strongest_Extension_entail_wit_5_2_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (i = 1)) (PreH14 : (cur = 0)) (PreH15 : (strength = 0)) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (best_idx < extensions_size_pre) ”
.

Definition Strongest_Extension_entail_wit_5_2_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (i >= extensions_size_pre)) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (i = 1)) (PreH14 : (cur = 0)) (PreH15 : (strength = 0)) (PreH16 : (1 <= i)) (PreH17 : (i <= extensions_size_pre)) (PreH18 : (best_prefix_state_153 rows i best_idx max )) ,
  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= best_idx) ”
.

Definition Strongest_Extension_entail_wit_6 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= ((string_length (class_l)) + 1 ))) (PreH2 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH3 : (0 < extensions_size_pre)) (PreH4 : (extensions_size_pre <= 100)) (PreH5 : (valid_string class_l )) (PreH6 : ((string_length (class_l)) <= 100)) (PreH7 : ((string_length (class_l)) < INT_MAX)) (PreH8 : (rows_well_formed_153 rows extensions_size_pre )) (PreH9 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH10 : (problem_153_pre_z class_l rows )) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size_pre)) (PreH13 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string row_ptr ext_l )
) \/
(
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ” 
  &&  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
).

Definition Strongest_Extension_entail_wit_6_split_goal_1 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_2 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) <= 100) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_3 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ (valid_string (row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))) ) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_4 := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((Znth (best_idx) (rows) ((@nil Z))) = (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))))) ”
.

Definition Strongest_Extension_entail_wit_6_split_goal_spatial := 
forall (extensions_size_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (max <= INT_MAX)) (PreH2 : (max >= INT_MIN)) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH5 : (0 < extensions_size_pre)) (PreH6 : (extensions_size_pre <= 100)) (PreH7 : (valid_string class_l )) (PreH8 : ((string_length (class_l)) <= 100)) (PreH9 : ((string_length (class_l)) < INT_MAX)) (PreH10 : (rows_well_formed_153 rows extensions_size_pre )) (PreH11 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH12 : (problem_153_pre_z class_l rows )) (PreH13 : (0 <= best_idx)) (PreH14 : (best_idx < extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
.

Definition Strongest_Extension_entail_wit_7 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (string_length (ext_l_2)))) (PreH2 : (retval = (string_length (class_l)))) (PreH3 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH4 : (0 <= ((string_length (class_l)) + 1 ))) (PreH5 : (n1 = 0)) (PreH6 : (n2 = 0)) (PreH7 : (k = 0)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < extensions_size)) (PreH10 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH11 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH12 : (ext_row_2 = (c_string (ext_l_2)))) (PreH13 : (valid_string ext_l_2 )) (PreH14 : ((string_length (ext_l_2)) <= 100)) (PreH15 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (store_string strongest ext_l_2 )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z))  (out: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (out = 0) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (retval_2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (strength_v <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (strength_v >= INT_MIN)) (PreH5 : (retval_2 = (string_length (ext_l_2)))) (PreH6 : (retval = (string_length (class_l)))) (PreH7 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH8 : (0 <= ((string_length (class_l)) + 1 ))) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (k = 0)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < extensions_size)) (PreH14 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH16 : (ext_row_2 = (c_string (ext_l_2)))) (PreH17 : (valid_string ext_l_2 )) (PreH18 : ((string_length (ext_l_2)) <= 100)) (PreH19 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (output_len_safe_153 class_l rows extensions_size ) ” 
  &&  “ (retval_2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (strongest <> 0) ”
  &&  (CharArray.full strongest ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "out" ) )) # Ptr  |-> 0)
).

Definition Strongest_Extension_entail_wit_7_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (strength_v <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (strength_v >= INT_MIN)) (PreH5 : (retval_2 = (string_length (ext_l_2)))) (PreH6 : (retval = (string_length (class_l)))) (PreH7 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH8 : (0 <= ((string_length (class_l)) + 1 ))) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (k = 0)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < extensions_size)) (PreH14 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH16 : (ext_row_2 = (c_string (ext_l_2)))) (PreH17 : (valid_string ext_l_2 )) (PreH18 : ((string_length (ext_l_2)) <= 100)) (PreH19 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (output_len_safe_153 class_l rows extensions_size ) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (strength_v <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (strength_v >= INT_MIN)) (PreH5 : (retval_2 = (string_length (ext_l_2)))) (PreH6 : (retval = (string_length (class_l)))) (PreH7 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH8 : (0 <= ((string_length (class_l)) + 1 ))) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (k = 0)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < extensions_size)) (PreH14 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH16 : (ext_row_2 = (c_string (ext_l_2)))) (PreH17 : (valid_string ext_l_2 )) (PreH18 : ((string_length (ext_l_2)) <= 100)) (PreH19 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (retval_2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_3 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (strength_v <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (strength_v >= INT_MIN)) (PreH5 : (retval_2 = (string_length (ext_l_2)))) (PreH6 : (retval = (string_length (class_l)))) (PreH7 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH8 : (0 <= ((string_length (class_l)) + 1 ))) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (k = 0)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < extensions_size)) (PreH14 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH16 : (ext_row_2 = (c_string (ext_l_2)))) (PreH17 : (valid_string ext_l_2 )) (PreH18 : ((string_length (ext_l_2)) <= 100)) (PreH19 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (strongest <> 0) ”
.

Definition Strongest_Extension_entail_wit_7_split_goal_spatial := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (strongest: Z) (retval: Z) (retval_2: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (strength_v <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (strength_v >= INT_MIN)) (PreH5 : (retval_2 = (string_length (ext_l_2)))) (PreH6 : (retval = (string_length (class_l)))) (PreH7 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH8 : (0 <= ((string_length (class_l)) + 1 ))) (PreH9 : (n1 = 0)) (PreH10 : (n2 = 0)) (PreH11 : (k = 0)) (PreH12 : (0 <= best_idx)) (PreH13 : (best_idx < extensions_size)) (PreH14 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH16 : (ext_row_2 = (c_string (ext_l_2)))) (PreH17 : (valid_string ext_l_2 )) (PreH18 : ((string_length (ext_l_2)) <= 100)) (PreH19 : ((string_length (ext_l_2)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  (CharArray.full strongest ((string_length ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) )
  **  ((( &( "out" ) )) # Ptr  |-> 0)
.

Definition Strongest_Extension_entail_wit_8 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (out = 0)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (strongest <> 0)) (PreH10 : (n1 = (string_length (class_l)))) (PreH11 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH12 : (output_len_safe_153 class_l rows extensions_size )) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  EX (k: Z)  (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n1) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full retval k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg retval k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (ext_l_2)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (out = 0)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (strongest <> 0)) (PreH10 : (n1 = (string_length (class_l)))) (PreH11 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH12 : (output_len_safe_153 class_l rows extensions_size )) ,
  (CharArray.undef_full retval ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest ((string_length (ext_l_2)) + 1 ) (c_string (ext_l_2)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
|--
  EX (k: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n1) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full retval k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg retval k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest (n2 + 1 ) (app ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
).

Definition Strongest_Extension_entail_wit_9 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k < n1)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n1)) ,
  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n1) ”
  &&  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
.

Definition Strongest_Extension_entail_wit_10 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH9 : (0 <= k)) (PreH10 : (k < n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons ((Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n1) ”
  &&  (CharArray.full out (k + 1 ) (sublist (0) ((k + 1 )) (class_l)) )
  **  (CharArray.undef_seg out (k + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH9 : (0 <= k)) (PreH10 : (k < n1)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (k) (class_l))) ((cons ((Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) = (sublist (0) ((k + 1 )) (class_l))) ”
  &&  emp
).

Definition Strongest_Extension_entail_wit_10_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH9 : (0 <= k)) (PreH10 : (k < n1)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (k) (class_l))) ((cons ((Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) = (sublist (0) ((k + 1 )) (class_l))) ”
.

Definition Strongest_Extension_entail_wit_11 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (k >= n1)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH10 : (0 <= k)) (PreH11 : (k <= n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (n1 + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n2) ”
  &&  (CharArray.full out ((n1 + 1 ) + 0 ) (app (class_l) ((cons (46) ((sublist (0) (0) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + 0 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (k >= n1)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons (46) ((@nil Z))))) )
|--
  “ (0 <= n2) ”
  &&  (CharArray.full out ((n1 + 1 ) + 0 ) (app (class_l) ((cons (46) ((sublist (0) (0) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))))) )
).

Definition Strongest_Extension_entail_wit_11_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (k >= n1)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons (46) ((@nil Z))))) )
|--
  “ (0 <= n2) ”
.

Definition Strongest_Extension_entail_wit_11_split_goal_spatial := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (k >= n1)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n1)) ,
  (CharArray.full out (k + 1 ) (app ((sublist (0) (k) (class_l))) ((cons (46) ((@nil Z))))) )
|--
  (CharArray.full out ((n1 + 1 ) + 0 ) (app (class_l) ((cons (46) ((sublist (0) (0) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))))) )
.

Definition Strongest_Extension_entail_wit_12 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k < n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n2) ”
  &&  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
.

Definition Strongest_Extension_entail_wit_13 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= ((n1 + 1 ) + k ))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH8 : (n1 = (string_length (class_l)))) (PreH9 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH10 : (0 <= k)) (PreH11 : (k < n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2))))))) ((cons ((Znth k (app (ext_l_2) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + 1 ) + k ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z)) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n2) ”
  &&  (CharArray.full out ((n1 + 1 ) + (k + 1 ) ) (app (class_l) ((cons (46) ((sublist (0) ((k + 1 )) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + (k + 1 ) ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (PreH1 : (0 <= (((n1 + 1 ) + k ) + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= ((n1 + 1 ) + k ))) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k < n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2))))))) ((cons ((Znth k (app (ext_l_2) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
|--
  (CharArray.full out ((n1 + 1 ) + (k + 1 ) ) (app (class_l) ((cons (46) ((sublist (0) ((k + 1 )) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))))) )
).

Definition Strongest_Extension_entail_wit_13_split_goal_spatial := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row_2: (@list Z)) (ext_l_2: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (PreH1 : (0 <= (((n1 + 1 ) + k ) + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= ((n1 + 1 ) + k ))) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k < n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2))))))) ((cons ((Znth k (app (ext_l_2) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
|--
  (CharArray.full out ((n1 + 1 ) + (k + 1 ) ) (app (class_l) ((cons (46) ((sublist (0) ((k + 1 )) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))))) )
.

Definition Strongest_Extension_entail_wit_14 := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= (n1 + 1 ))) (PreH3 : (0 <= ((n1 + 1 ) + k ))) (PreH4 : (k >= n2)) (PreH5 : (0 <= best_idx)) (PreH6 : (best_idx < extensions_size)) (PreH7 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH9 : (n1 = (string_length (class_l)))) (PreH10 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH11 : (0 <= k)) (PreH12 : (k <= n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2))))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((n1 + 1 ) + n2 ) + 1 ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (ext_l: (@list Z))  (ext_row: (@list Z))  (i: Z)  (strength_v: Z)  (max_v: Z)  (cur_p: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (i = extensions_size) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (k = n2) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (problem_153_spec_z class_l rows (output_payload_153 (class_l) (ext_l)) ) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "max" ) )) # Int  |-> max_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string out (output_payload_153 (class_l) (ext_l)) )
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l_2: (@list Z)) (ext_row_2: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (0 <= (((n1 + 1 ) + k ) + 1 ))) (PreH2 : (0 <= (n2 + 1 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= ((n1 + 1 ) + k ))) (PreH5 : (k >= n2)) (PreH6 : (0 <= best_idx)) (PreH7 : (best_idx < extensions_size)) (PreH8 : (ext_row_2 = (Znth (best_idx) (rows) ((@nil Z))))) (PreH9 : (ext_l_2 = (row_payload_z_153 (ext_row_2)))) (PreH10 : (n1 = (string_length (class_l)))) (PreH11 : (n2 = (row_len_z_153 (ext_row_2)))) (PreH12 : (0 <= k)) (PreH13 : (k <= n2)) ,
  (CharArray.full out (((n1 + 1 ) + k ) + 1 ) (app ((app (class_l) ((cons (46) ((sublist (0) (k) (ext_l_2))))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (strength_v: Z)  (max_v: Z)  (cur_p: Z) ,
  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (k = n2) ” 
  &&  “ (problem_153_spec_z class_l rows (output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))) ) ”
  &&  (CharArray.full out ((string_length ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) + 1 ) (c_string ((output_payload_153 (class_l) ((row_payload_z_153 ((Znth (best_idx) (rows) ((@nil Z))))))))) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "max" ) )) # Int  |-> max_v)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "i" ) )) # Int  |-> extensions_size)
).

Definition Strongest_Extension_return_wit_1 := 
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (i: Z) (n1: Z) (n2: Z) (k: Z) (class_name: Z) (extensions: Z) (out: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (i = extensions_size)) (PreH4 : (n1 = (string_length (class_l)))) (PreH5 : (n2 = (row_len_z_153 (ext_row)))) (PreH6 : (k = n2)) (PreH7 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH8 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH9 : (problem_153_spec_z class_l rows (output_payload_153 (class_l) (ext_l)) )) ,
  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string out (output_payload_153 (class_l) (ext_l)) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string out out_l )
) \/
(
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (i: Z) (n1: Z) (n2: Z) (k: Z) (class_name: Z) (extensions: Z) (out: Z) (PreH1 : (0 <= ((string_length ((output_payload_153 (class_l) (ext_l)))) + 1 ))) (PreH2 : (0 <= ((string_length (class_l)) + 1 ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (i = extensions_size)) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (k = n2)) (PreH9 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH10 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH11 : (problem_153_spec_z class_l rows (output_payload_153 (class_l) (ext_l)) )) ,
  (CharArray.full out ((string_length ((output_payload_153 (class_l) (ext_l)))) + 1 ) (c_string ((output_payload_153 (class_l) (ext_l)))) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_153_spec_z class_l rows out_l ) ”
  &&  (CharArray.full out ((string_length (out_l)) + 1 ) (c_string (out_l)) )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
).

Definition Strongest_Extension_partial_solve_wit_1 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z))  __default__List_Z (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) ,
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
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ”
  &&  (((extensions_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth 0 rows __default__List_Z))) (Znth 0 rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre 0 row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_2_pure := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (class_name: Z) (extensions_size: Z) (extensions: Z) (strongest: Z) (PreH1 : (cur = 0)) (PreH2 : (max = 0)) (PreH3 : (strength = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (i = 0)) (PreH6 : (ext_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (ext_row = (c_string (ext_l)))) (PreH9 : (valid_string ext_l )) (PreH10 : ((string_length (ext_l)) <= 100)) (PreH11 : ((string_length (ext_l)) < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "strength" ) )) # Int  |-> strength)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string strongest ext_l )
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_2_aux := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur: Z) (max: Z) (strength: Z) (best_idx: Z) (i: Z) (class_name: Z) (extensions_size: Z) (extensions: Z) (strongest: Z) (PreH1 : (cur = 0)) (PreH2 : (max = 0)) (PreH3 : (strength = 0)) (PreH4 : (best_idx = 0)) (PreH5 : (i = 0)) (PreH6 : (ext_row = (Znth (0) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (ext_row = (c_string (ext_l)))) (PreH9 : (valid_string ext_l )) (PreH10 : ((string_length (ext_l)) <= 100)) (PreH11 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (ext_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (cur = 0) ” 
  &&  “ (max = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (best_idx = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (ext_row = (Znth (0) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string strongest ext_l )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_2 := Strongest_Extension_partial_solve_wit_2_pure -> Strongest_Extension_partial_solve_wit_2_aux.

Definition Strongest_Extension_partial_solve_wit_3 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (cur: Z) (i: Z)  __default__List_Z (PreH1 : (i < extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (i = 1)) (PreH11 : (cur = 0)) (PreH12 : (strength = 0)) (PreH13 : (1 <= i)) (PreH14 : (i <= extensions_size_pre)) (PreH15 : (best_prefix_state_153 rows i best_idx max )) ,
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
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (i = 1) ” 
  &&  “ (cur = 0) ” 
  &&  “ (strength = 0) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_4 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z) (strength: Z) (prev_l: (@list Z)) (prev_row: (@list Z)) (i: Z)  __default__List_Z (PreH1 : (i < extensions_size_pre)) (PreH2 : (0 < extensions_size_pre)) (PreH3 : (extensions_size_pre <= 100)) (PreH4 : (valid_string class_l )) (PreH5 : ((string_length (class_l)) <= 100)) (PreH6 : ((string_length (class_l)) < INT_MAX)) (PreH7 : (rows_well_formed_153 rows extensions_size_pre )) (PreH8 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH9 : (problem_153_pre_z class_l rows )) (PreH10 : (1 < i)) (PreH11 : (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z))))) (PreH12 : (prev_l = (row_payload_z_153 (prev_row)))) (PreH13 : (strength = (extension_strength_z (prev_l)))) (PreH14 : (1 <= i)) (PreH15 : (i <= extensions_size_pre)) (PreH16 : (best_prefix_state_153 rows i best_idx max )) ,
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
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 < i) ” 
  &&  “ (prev_row = (Znth ((i - 1 )) (rows) ((@nil Z)))) ” 
  &&  “ (prev_l = (row_payload_z_153 (prev_row))) ” 
  &&  “ (strength = (extension_strength_z (prev_l))) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ”
  &&  (((extensions_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre i row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_5_pure := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (strongest_p: Z) (old_strength: Z) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i < extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows i best_idx max )) (PreH12 : (0 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH15 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH16 : (ext_row = (c_string (ext_l)))) (PreH17 : (valid_string ext_l )) (PreH18 : ((string_length (ext_l)) <= 100)) (PreH19 : ((string_length (ext_l)) < INT_MAX)) ,
  ((( &( "class_name" ) )) # Ptr  |-> class_name_pre)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions_pre)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest_p)
  **  ((( &( "strength" ) )) # Int  |-> old_strength)
  **  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (store_string cur ext_l )
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_5_aux := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (i: Z) (max: Z) (best_idx: Z) (cur: Z) (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (1 <= i)) (PreH10 : (i < extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows i best_idx max )) (PreH12 : (0 <= i)) (PreH13 : (i < extensions_size_pre)) (PreH14 : (ext_row = (Znth (i) (rows) ((@nil Z))))) (PreH15 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH16 : (ext_row = (c_string (ext_l)))) (PreH17 : (valid_string ext_l )) (PreH18 : ((string_length (ext_l)) <= 100)) (PreH19 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string class_name_pre class_l )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
  **  (store_string cur ext_l )
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ” 
  &&  “ (0 <= ((string_length (ext_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 < extensions_size_pre) ” 
  &&  “ (extensions_size_pre <= 100) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) <= 100) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows i best_idx max ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < extensions_size_pre) ” 
  &&  “ (ext_row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string cur ext_l )
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions_pre extensions_size_pre rows )
.

Definition Strongest_Extension_partial_solve_wit_5 := Strongest_Extension_partial_solve_wit_5_pure -> Strongest_Extension_partial_solve_wit_5_aux.

Definition Strongest_Extension_partial_solve_wit_6 := 
forall (extensions_size_pre: Z) (extensions_pre: Z) (class_name_pre: Z) (rows: (@list (@list Z))) (class_l: (@list Z)) (best_idx: Z) (max: Z)  __default__List_Z (PreH1 : (0 < extensions_size_pre)) (PreH2 : (extensions_size_pre <= 100)) (PreH3 : (valid_string class_l )) (PreH4 : ((string_length (class_l)) <= 100)) (PreH5 : ((string_length (class_l)) < INT_MAX)) (PreH6 : (rows_well_formed_153 rows extensions_size_pre )) (PreH7 : (output_len_safe_153 class_l rows extensions_size_pre )) (PreH8 : (problem_153_pre_z class_l rows )) (PreH9 : (0 <= best_idx)) (PreH10 : (best_idx < extensions_size_pre)) (PreH11 : (best_prefix_state_153 rows extensions_size_pre best_idx max )) ,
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
  &&  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (rows_well_formed_153 rows extensions_size_pre ) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size_pre ) ” 
  &&  “ (problem_153_pre_z class_l rows ) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size_pre) ” 
  &&  “ (best_prefix_state_153 rows extensions_size_pre best_idx max ) ”
  &&  (((extensions_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full class_name_pre ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i extensions_pre extensions_size_pre best_idx row_ptr rows )
.

Definition Strongest_Extension_partial_solve_wit_7_pure := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (n1 = 0)) (PreH2 : (n2 = 0)) (PreH3 : (k = 0)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (ext_row = (c_string (ext_l)))) (PreH9 : (valid_string ext_l )) (PreH10 : ((string_length (ext_l)) <= 100)) (PreH11 : ((string_length (ext_l)) < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  (store_string strongest ext_l )
|--
  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (valid_string class_l ) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (extensions_size <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n2 >= INT_MIN)) (PreH11 : (n1 >= INT_MIN)) (PreH12 : (strength_v >= INT_MIN)) (PreH13 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH14 : (0 <= ((string_length (class_l)) + 1 ))) (PreH15 : (n1 = 0)) (PreH16 : (n2 = 0)) (PreH17 : (k = 0)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < extensions_size)) (PreH20 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH21 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH22 : (ext_row = (c_string (ext_l)))) (PreH23 : (valid_string ext_l )) (PreH24 : ((string_length (ext_l)) <= 100)) (PreH25 : ((string_length (ext_l)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (valid_string class_l ) ” 
  &&  “ ((string_length (class_l)) < INT_MAX) ”
).

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (extensions_size <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n2 >= INT_MIN)) (PreH11 : (n1 >= INT_MIN)) (PreH12 : (strength_v >= INT_MIN)) (PreH13 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH14 : (0 <= ((string_length (class_l)) + 1 ))) (PreH15 : (n1 = 0)) (PreH16 : (n2 = 0)) (PreH17 : (k = 0)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < extensions_size)) (PreH20 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH21 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH22 : (ext_row = (c_string (ext_l)))) (PreH23 : (valid_string ext_l )) (PreH24 : ((string_length (ext_l)) <= 100)) (PreH25 : ((string_length (ext_l)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (valid_string class_l ) ”
.

Definition Strongest_Extension_partial_solve_wit_7_pure_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (extensions_size <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n2 <= INT_MAX)) (PreH5 : (n1 <= INT_MAX)) (PreH6 : (strength_v <= INT_MAX)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (n2 >= INT_MIN)) (PreH11 : (n1 >= INT_MIN)) (PreH12 : (strength_v >= INT_MIN)) (PreH13 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH14 : (0 <= ((string_length (class_l)) + 1 ))) (PreH15 : (n1 = 0)) (PreH16 : (n2 = 0)) (PreH17 : (k = 0)) (PreH18 : (0 <= best_idx)) (PreH19 : (best_idx < extensions_size)) (PreH20 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH21 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH22 : (ext_row = (c_string (ext_l)))) (PreH23 : (valid_string ext_l )) (PreH24 : ((string_length (ext_l)) <= 100)) (PreH25 : ((string_length (ext_l)) < INT_MAX)) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ ((string_length (class_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_7_aux := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (n1 = 0)) (PreH2 : (n2 = 0)) (PreH3 : (k = 0)) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < extensions_size)) (PreH6 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH7 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH8 : (ext_row = (c_string (ext_l)))) (PreH9 : (valid_string ext_l )) (PreH10 : ((string_length (ext_l)) <= 100)) (PreH11 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ ((string_length (class_l)) < INT_MAX) ” 
  &&  “ (valid_string class_l ) ” 
  &&  “ (0 <= ((string_length (ext_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (n1 = 0) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string class_name class_l )
  **  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_7 := Strongest_Extension_partial_solve_wit_7_pure -> Strongest_Extension_partial_solve_wit_7_aux.

Definition Strongest_Extension_partial_solve_wit_8_pure := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (cur_p: Z) (strength_v: Z) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (n1 = 0)) (PreH5 : (n2 = 0)) (PreH6 : (k = 0)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size)) (PreH9 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH10 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH11 : (ext_row = (c_string (ext_l)))) (PreH12 : (valid_string ext_l )) (PreH13 : ((string_length (ext_l)) <= 100)) (PreH14 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string class_name class_l )
  **  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur_p)
  **  ((( &( "strength" ) )) # Int  |-> strength_v)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_8_aux := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (n1: Z) (n2: Z) (k: Z) (best_idx: Z) (extensions_size: Z) (class_name: Z) (extensions: Z) (strongest: Z) (retval: Z) (PreH1 : (retval = (string_length (class_l)))) (PreH2 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH3 : (0 <= ((string_length (class_l)) + 1 ))) (PreH4 : (n1 = 0)) (PreH5 : (n2 = 0)) (PreH6 : (k = 0)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < extensions_size)) (PreH9 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH10 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH11 : (ext_row = (c_string (ext_l)))) (PreH12 : (valid_string ext_l )) (PreH13 : ((string_length (ext_l)) <= 100)) (PreH14 : ((string_length (ext_l)) < INT_MAX)) ,
  (store_string class_name class_l )
  **  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ” 
  &&  “ (retval = (string_length (class_l))) ” 
  &&  “ (0 <= ((string_length (ext_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (n1 = 0) ” 
  &&  “ (n2 = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (ext_row = (c_string (ext_l))) ” 
  &&  “ (valid_string ext_l ) ” 
  &&  “ ((string_length (ext_l)) <= 100) ” 
  &&  “ ((string_length (ext_l)) < INT_MAX) ”
  &&  (store_string strongest ext_l )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_8 := Strongest_Extension_partial_solve_wit_8_pure -> Strongest_Extension_partial_solve_wit_8_aux.

Definition Strongest_Extension_partial_solve_wit_9_pure := 
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  (store_string class_name class_l )
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((n1 + n2 ) + 2 ) > 0) ”
) \/
(
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (extensions_size <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (n2 >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH10 : (0 <= ((string_length (class_l)) + 1 ))) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size)) (PreH13 : (out = 0)) (PreH14 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH16 : (strongest <> 0)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (row_len_z_153 (ext_row)))) (PreH19 : (output_len_safe_153 class_l rows extensions_size )) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (((n1 + n2 ) + 2 ) < INT_MAX) ”
).

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_1 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (extensions_size <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (n2 >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH10 : (0 <= ((string_length (class_l)) + 1 ))) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size)) (PreH13 : (out = 0)) (PreH14 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH16 : (strongest <> 0)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (row_len_z_153 (ext_row)))) (PreH19 : (output_len_safe_153 class_l rows extensions_size )) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  “ (((n1 + n2 ) + 2 ) > 0) ”
.

Definition Strongest_Extension_partial_solve_wit_9_pure_split_goal_2 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (n2 <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (extensions_size <= INT_MAX)) (PreH4 : (best_idx <= INT_MAX)) (PreH5 : (n2 >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (extensions_size >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (0 <= ((string_length (ext_l)) + 1 ))) (PreH10 : (0 <= ((string_length (class_l)) + 1 ))) (PreH11 : (0 <= best_idx)) (PreH12 : (best_idx < extensions_size)) (PreH13 : (out = 0)) (PreH14 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH15 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH16 : (strongest <> 0)) (PreH17 : (n1 = (string_length (class_l)))) (PreH18 : (n2 = (row_len_z_153 (ext_row)))) (PreH19 : (output_len_safe_153 class_l rows extensions_size )) ,
  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "extensions_size" ) )) # Int  |-> extensions_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strongest" ) )) # Ptr  |-> strongest)
  **  ((( &( "n1" ) )) # Int  |-> n1)
  **  ((( &( "n2" ) )) # Int  |-> n2)
  **  ((( &( "class_name" ) )) # Ptr  |-> class_name)
  **  ((( &( "extensions" ) )) # Ptr  |-> extensions)
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  “ (((n1 + n2 ) + 2 ) < INT_MAX) ”
.

Definition Strongest_Extension_partial_solve_wit_9_aux := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (out: Z) (strongest: Z) (n1: Z) (n2: Z) (class_name: Z) (extensions: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (out = 0)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (strongest <> 0)) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (output_len_safe_153 class_l rows extensions_size )) ,
  (store_string class_name class_l )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (store_string strongest ext_l )
|--
  “ (((n1 + n2 ) + 2 ) < INT_MAX) ” 
  &&  “ (((n1 + n2 ) + 2 ) > 0) ” 
  &&  “ (0 <= ((string_length (ext_l)) + 1 )) ” 
  &&  “ (0 <= ((string_length (class_l)) + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (out = 0) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (strongest <> 0) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (output_len_safe_153 class_l rows extensions_size ) ”
  &&  (CharArray.full strongest ((string_length (ext_l)) + 1 ) (c_string (ext_l)) )
  **  (CharArray.full class_name ((string_length (class_l)) + 1 ) (c_string (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_9 := Strongest_Extension_partial_solve_wit_9_pure -> Strongest_Extension_partial_solve_wit_9_aux.

Definition Strongest_Extension_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n1)) ,
  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n2 + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n1) ”
  &&  (((class_name + (k * sizeof(CHAR) ) )) # Char  |-> (Znth k (app (class_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i class_name k 0 (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
.

Definition Strongest_Extension_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n2 + 1 ))) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k < n1)) ,
  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= (n2 + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n1) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
.

Definition Strongest_Extension_partial_solve_wit_12 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n1)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n1)) ,
  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.undef_seg out k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n2 + 1 )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (k >= n1) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n1) ”
  &&  (((out + (n1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out n1 k ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out k (sublist (0) (k) (class_l)) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
.

Definition Strongest_Extension_partial_solve_wit_13 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= best_idx)) (PreH2 : (best_idx < extensions_size)) (PreH3 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH4 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH5 : (n1 = (string_length (class_l)))) (PreH6 : (n2 = (row_len_z_153 (ext_row)))) (PreH7 : (0 <= k)) (PreH8 : (k < n2)) ,
  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= ((n1 + 1 ) + k )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n2) ”
  &&  (((strongest + (k * sizeof(CHAR) ) )) # Char  |-> (Znth k (app (ext_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i strongest k 0 (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_14 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (ext_row: (@list Z)) (ext_l: (@list Z)) (best_idx: Z) (extensions_size: Z) (n1: Z) (n2: Z) (k: Z) (out: Z) (class_name: Z) (extensions: Z) (strongest: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= ((n1 + 1 ) + k ))) (PreH3 : (0 <= best_idx)) (PreH4 : (best_idx < extensions_size)) (PreH5 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH6 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH7 : (n1 = (string_length (class_l)))) (PreH8 : (n2 = (row_len_z_153 (ext_row)))) (PreH9 : (0 <= k)) (PreH10 : (k < n2)) ,
  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
|--
  “ (0 <= (n2 + 1 )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= ((n1 + 1 ) + k )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < n2) ”
  &&  (((out + (((n1 + 1 ) + k ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + 1 ) + k ) ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
.

Definition Strongest_Extension_partial_solve_wit_15 := 
forall (rows: (@list (@list Z))) (class_l: (@list Z)) (strongest: Z) (extensions: Z) (class_name: Z) (out: Z) (k: Z) (n2: Z) (n1: Z) (ext_l: (@list Z)) (ext_row: (@list Z)) (extensions_size: Z) (best_idx: Z) (PreH1 : (k >= n2)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < extensions_size)) (PreH4 : (ext_row = (Znth (best_idx) (rows) ((@nil Z))))) (PreH5 : (ext_l = (row_payload_z_153 (ext_row)))) (PreH6 : (n1 = (string_length (class_l)))) (PreH7 : (n2 = (row_len_z_153 (ext_row)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n2)) ,
  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.undef_seg out ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n2 + 1 )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= ((n1 + 1 ) + k )) ” 
  &&  “ (k >= n2) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < extensions_size) ” 
  &&  “ (ext_row = (Znth (best_idx) (rows) ((@nil Z)))) ” 
  &&  “ (ext_l = (row_payload_z_153 (ext_row))) ” 
  &&  “ (n1 = (string_length (class_l))) ” 
  &&  “ (n2 = (row_len_z_153 (ext_row))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n2) ”
  &&  (((out + (((n1 + 1 ) + n2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((n1 + 1 ) + n2 ) ((n1 + 1 ) + k ) ((n1 + n2 ) + 2 ) )
  **  (CharArray.full out ((n1 + 1 ) + k ) (app (class_l) ((cons (46) ((sublist (0) (k) (ext_l)))))) )
  **  (CharArray.full class_name (n1 + 1 ) (app (class_l) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full extensions extensions_size rows )
  **  (CharArray.full strongest (n2 + 1 ) (app (ext_l) ((cons (0) ((@nil Z))))) )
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
Axiom proof_of_extension_strength_safety_wit_26 : extension_strength_safety_wit_26.
Axiom proof_of_extension_strength_safety_wit_27 : extension_strength_safety_wit_27.
Axiom proof_of_extension_strength_safety_wit_28 : extension_strength_safety_wit_28.
Axiom proof_of_extension_strength_safety_wit_29 : extension_strength_safety_wit_29.
Axiom proof_of_extension_strength_safety_wit_30 : extension_strength_safety_wit_30.
Axiom proof_of_extension_strength_safety_wit_31 : extension_strength_safety_wit_31.
Axiom proof_of_extension_strength_safety_wit_32 : extension_strength_safety_wit_32.
Axiom proof_of_extension_strength_safety_wit_33 : extension_strength_safety_wit_33.
Axiom proof_of_extension_strength_safety_wit_34 : extension_strength_safety_wit_34.
Axiom proof_of_extension_strength_safety_wit_35 : extension_strength_safety_wit_35.
Axiom proof_of_extension_strength_safety_wit_36 : extension_strength_safety_wit_36.
Axiom proof_of_extension_strength_safety_wit_37 : extension_strength_safety_wit_37.
Axiom proof_of_extension_strength_safety_wit_38 : extension_strength_safety_wit_38.
Axiom proof_of_extension_strength_safety_wit_39 : extension_strength_safety_wit_39.
Axiom proof_of_extension_strength_safety_wit_40 : extension_strength_safety_wit_40.
Axiom proof_of_extension_strength_safety_wit_41 : extension_strength_safety_wit_41.
Axiom proof_of_extension_strength_safety_wit_42 : extension_strength_safety_wit_42.
Axiom proof_of_extension_strength_safety_wit_43 : extension_strength_safety_wit_43.
Axiom proof_of_extension_strength_safety_wit_44 : extension_strength_safety_wit_44.
Axiom proof_of_extension_strength_safety_wit_45 : extension_strength_safety_wit_45.
Axiom proof_of_extension_strength_safety_wit_46 : extension_strength_safety_wit_46.
Axiom proof_of_extension_strength_safety_wit_47 : extension_strength_safety_wit_47.
Axiom proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Axiom proof_of_extension_strength_entail_wit_2_1 : extension_strength_entail_wit_2_1.
Axiom proof_of_extension_strength_entail_wit_2_2 : extension_strength_entail_wit_2_2.
Axiom proof_of_extension_strength_entail_wit_2_3 : extension_strength_entail_wit_2_3.
Axiom proof_of_extension_strength_entail_wit_2_4 : extension_strength_entail_wit_2_4.
Axiom proof_of_extension_strength_entail_wit_2_5 : extension_strength_entail_wit_2_5.
Axiom proof_of_extension_strength_entail_wit_2_6 : extension_strength_entail_wit_2_6.
Axiom proof_of_extension_strength_entail_wit_2_7 : extension_strength_entail_wit_2_7.
Axiom proof_of_extension_strength_entail_wit_2_8 : extension_strength_entail_wit_2_8.
Axiom proof_of_extension_strength_entail_wit_2_9 : extension_strength_entail_wit_2_9.
Axiom proof_of_extension_strength_entail_wit_2_10 : extension_strength_entail_wit_2_10.
Axiom proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Axiom proof_of_extension_strength_return_wit_2 : extension_strength_return_wit_2.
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
Axiom proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Axiom proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Axiom proof_of_Strongest_Extension_entail_wit_3_1 : Strongest_Extension_entail_wit_3_1.
Axiom proof_of_Strongest_Extension_entail_wit_3_2 : Strongest_Extension_entail_wit_3_2.
Axiom proof_of_Strongest_Extension_entail_wit_4_1 : Strongest_Extension_entail_wit_4_1.
Axiom proof_of_Strongest_Extension_entail_wit_4_2 : Strongest_Extension_entail_wit_4_2.
Axiom proof_of_Strongest_Extension_entail_wit_5_1 : Strongest_Extension_entail_wit_5_1.
Axiom proof_of_Strongest_Extension_entail_wit_5_2 : Strongest_Extension_entail_wit_5_2.
Axiom proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Axiom proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Axiom proof_of_Strongest_Extension_entail_wit_8 : Strongest_Extension_entail_wit_8.
Axiom proof_of_Strongest_Extension_entail_wit_9 : Strongest_Extension_entail_wit_9.
Axiom proof_of_Strongest_Extension_entail_wit_10 : Strongest_Extension_entail_wit_10.
Axiom proof_of_Strongest_Extension_entail_wit_11 : Strongest_Extension_entail_wit_11.
Axiom proof_of_Strongest_Extension_entail_wit_12 : Strongest_Extension_entail_wit_12.
Axiom proof_of_Strongest_Extension_entail_wit_13 : Strongest_Extension_entail_wit_13.
Axiom proof_of_Strongest_Extension_entail_wit_14 : Strongest_Extension_entail_wit_14.
Axiom proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_1 : Strongest_Extension_partial_solve_wit_1.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2_pure : Strongest_Extension_partial_solve_wit_2_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_2 : Strongest_Extension_partial_solve_wit_2.
Axiom proof_of_Strongest_Extension_partial_solve_wit_3 : Strongest_Extension_partial_solve_wit_3.
Axiom proof_of_Strongest_Extension_partial_solve_wit_4 : Strongest_Extension_partial_solve_wit_4.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5_pure : Strongest_Extension_partial_solve_wit_5_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_5 : Strongest_Extension_partial_solve_wit_5.
Axiom proof_of_Strongest_Extension_partial_solve_wit_6 : Strongest_Extension_partial_solve_wit_6.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_7 : Strongest_Extension_partial_solve_wit_7.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8_pure : Strongest_Extension_partial_solve_wit_8_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_8 : Strongest_Extension_partial_solve_wit_8.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Axiom proof_of_Strongest_Extension_partial_solve_wit_9 : Strongest_Extension_partial_solve_wit_9.
Axiom proof_of_Strongest_Extension_partial_solve_wit_10 : Strongest_Extension_partial_solve_wit_10.
Axiom proof_of_Strongest_Extension_partial_solve_wit_11 : Strongest_Extension_partial_solve_wit_11.
Axiom proof_of_Strongest_Extension_partial_solve_wit_12 : Strongest_Extension_partial_solve_wit_12.
Axiom proof_of_Strongest_Extension_partial_solve_wit_13 : Strongest_Extension_partial_solve_wit_13.
Axiom proof_of_Strongest_Extension_partial_solve_wit_14 : Strongest_Extension_partial_solve_wit_14.
Axiom proof_of_Strongest_Extension_partial_solve_wit_15 : Strongest_Extension_partial_solve_wit_15.

End VC_Correct.
