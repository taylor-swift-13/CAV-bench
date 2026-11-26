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
Require Import malloc.
Require Import p030_get_positive.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p030_get_positive -----*)

Definition p030_get_positive_safety_wit_1 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (PreH1 : (0 <= l_size_pre)) (PreH2 : ((Zlength (src)) = l_size_pre)) (PreH3 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_2 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_3 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (0 <= l_size_pre)) (PreH2 : ((Zlength (src)) = l_size_pre)) (PreH3 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.undef_full retval l_size_pre )
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_4 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_5 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (0 <= l_size_pre)) (PreH2 : ((Zlength (src)) = l_size_pre)) (PreH3 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.undef_full retval l_size_pre )
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_6 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : ((Zlength (src)) = l_size_pre)) (PreH5 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ False ”
.

Definition p030_get_positive_safety_wit_7 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : ((Zlength (src)) = l_size_pre)) (PreH5 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_8 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.undef_full retval l_size_pre )
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_9 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval l_size_pre )
  **  ((( &( "data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_10 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : (i < l_size_pre)) (PreH2 : (src = (app (prefix) (suffix)))) (PreH3 : (i = (Zlength (prefix)))) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size = (Zlength (out)))) (PreH10 : (get_positive_result prefix out )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p030_get_positive_safety_wit_11 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.seg data 0 (out_size + 1 ) (app (out) ((cons ((Znth i src 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p030_get_positive_safety_wit_12 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.seg data 0 (out_size + 1 ) (app (out) ((cons ((Znth i src 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p030_get_positive_safety_wit_13 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.seg data 0 (out_size + 1 ) (app (out) ((cons ((Znth i src 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_safety_wit_14 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p030_get_positive_entail_wit_1 := 
(
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.undef_full retval l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  EX (out: (@list Z))  (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ (0 = (Zlength (prefix))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg retval 0 0 out )
  **  (IntArray.undef_seg retval 0 l_size_pre )
) \/
(
forall (l_size_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  TT && emp 
|--
  EX (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ (0 = (Zlength (prefix))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (get_positive_result prefix (@nil Z) ) ”
  &&  emp
).

Definition p030_get_positive_entail_wit_2_1 := 
(
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out_2: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix_2: (@list Z)) (suffix_2: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix_2) (suffix_2)))) (PreH4 : (i = (Zlength (prefix_2)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out_2)))) (PreH11 : (get_positive_result prefix_2 out_2 )) ,
  (IntArray.seg data 0 (out_size + 1 ) (app (out_2) ((cons ((Znth i src 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  EX (out: (@list Z))  (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ ((i + 1 ) = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 (out_size + 1 ) out )
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
) \/
(
forall (l_size_pre: Z) (src: (@list Z)) (out_2: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix_2: (@list Z)) (suffix_2: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix_2) (suffix_2)))) (PreH4 : (i = (Zlength (prefix_2)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out_2)))) (PreH11 : (get_positive_result prefix_2 out_2 )) ,
  TT && emp 
|--
  EX (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ ((i + 1 ) = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (out_2) ((cons ((Znth i src 0)) ((@nil Z)))))))) ” 
  &&  “ (get_positive_result prefix (app (out_2) ((cons ((Znth i src 0)) ((@nil Z))))) ) ”
  &&  emp
).

Definition p030_get_positive_entail_wit_2_2 := 
(
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out_2: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix_2: (@list Z)) (suffix_2: (@list Z)) (PreH1 : ((Znth i src 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix_2) (suffix_2)))) (PreH4 : (i = (Zlength (prefix_2)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out_2)))) (PreH11 : (get_positive_result prefix_2 out_2 )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out_2 )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  EX (out: (@list Z))  (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ ((i + 1 ) = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
) \/
(
forall (l_size_pre: Z) (src: (@list Z)) (out_2: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix_2: (@list Z)) (suffix_2: (@list Z)) (PreH1 : ((Znth i src 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix_2) (suffix_2)))) (PreH4 : (i = (Zlength (prefix_2)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out_2)))) (PreH11 : (get_positive_result prefix_2 out_2 )) ,
  TT && emp 
|--
  EX (prefix: (@list Z))  (suffix: (@list Z)) ,
  “ (src = (app (prefix) (suffix))) ” 
  &&  “ ((i + 1 ) = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (i + 1 )) ” 
  &&  “ (out_size = (Zlength (out_2))) ” 
  &&  “ (get_positive_result prefix out_2 ) ”
  &&  emp
).

Definition p030_get_positive_return_wit_1 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out_2: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : (i >= l_size_pre)) (PreH2 : (src = (app (prefix) (suffix)))) (PreH3 : (i = (Zlength (prefix)))) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size = (Zlength (out_2)))) (PreH10 : (get_positive_result prefix out_2 )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> data)
  **  (IntArray.seg data 0 out_size out_2 )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  (EX (out_data_pre_v: Z)  (out: (@list Z)) ,
  “ (get_positive_result src out ) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= l_size_pre) ” 
  &&  “ (out_size = (Zlength (out))) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v)
  **  (IntArray.full out_data_pre_v out_size out ))
  ||
  (EX (out_data_pre_v_2: Z) ,
  “ (out_size = 0) ” 
  &&  “ (out_data_pre_v_2 = 0) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v_2))
.

Definition p030_get_positive_return_wit_2 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : ((Zlength (src)) = l_size_pre)) (PreH5 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  (EX (out_data_pre_v: Z)  (out: (@list Z)) ,
  “ (get_positive_result src out ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (Zlength (out))) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v)
  **  (IntArray.full out_data_pre_v 0 out ))
  ||
  (EX (out_data_pre_v_2: Z) ,
  “ (0 = 0) ” 
  &&  “ (out_data_pre_v_2 = 0) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v_2))
.

Definition p030_get_positive_return_wit_3 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : ((Zlength (src)) = l_size_pre)) (PreH4 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.undef_full retval l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |-> 0)
|--
  (EX (out_data_pre_v: Z)  (out: (@list Z)) ,
  “ (get_positive_result src out ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (Zlength (out))) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v)
  **  (IntArray.full out_data_pre_v 0 out ))
  ||
  (EX (out_data_pre_v_2: Z) ,
  “ (0 = 0) ” 
  &&  “ (out_data_pre_v_2 = 0) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  ((out_data_pre) # Ptr  |-> out_data_pre_v_2))
.

Definition p030_get_positive_partial_solve_wit_1_pure := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (PreH1 : (0 <= l_size_pre)) (PreH2 : ((Zlength (src)) = l_size_pre)) (PreH3 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  ((( &( "data" ) )) # Ptr  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ ((l_size_pre * sizeof(INT) ) = (l_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre <= (INT_MAX ÷ 4 )) ”
.

Definition p030_get_positive_partial_solve_wit_1_aux := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (PreH1 : (0 <= l_size_pre)) (PreH2 : ((Zlength (src)) = l_size_pre)) (PreH3 : (l_size_pre <= (INT_MAX ÷ 4 ))) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
|--
  “ ((l_size_pre * sizeof(INT) ) = (l_size_pre * sizeof(INT) )) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre <= (INT_MAX ÷ 4 )) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ ((Zlength (src)) = l_size_pre) ” 
  &&  “ (l_size_pre <= (INT_MAX ÷ 4 )) ”
  &&  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
.

Definition p030_get_positive_partial_solve_wit_1 := p030_get_positive_partial_solve_wit_1_pure -> p030_get_positive_partial_solve_wit_1_aux.

Definition p030_get_positive_partial_solve_wit_2 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : (i < l_size_pre)) (PreH2 : (src = (app (prefix) (suffix)))) (PreH3 : (i = (Zlength (prefix)))) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= out_size)) (PreH8 : (out_size <= i)) (PreH9 : (out_size = (Zlength (out)))) (PreH10 : (get_positive_result prefix out )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  “ (i < l_size_pre) ” 
  &&  “ (src = (app (prefix) (suffix))) ” 
  &&  “ (i = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> (Znth i src 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
.

Definition p030_get_positive_partial_solve_wit_3 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  “ ((Znth i src 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (src = (app (prefix) (suffix))) ” 
  &&  “ (i = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> (Znth i src 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
.

Definition p030_get_positive_partial_solve_wit_4 := 
forall (out_data_pre: Z) (l_size_pre: Z) (l_pre: Z) (src: (@list Z)) (out: (@list Z)) (out_size: Z) (data: Z) (i: Z) (prefix: (@list Z)) (suffix: (@list Z)) (PreH1 : ((Znth i src 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (src = (app (prefix) (suffix)))) (PreH4 : (i = (Zlength (prefix)))) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= out_size)) (PreH9 : (out_size <= i)) (PreH10 : (out_size = (Zlength (out)))) (PreH11 : (get_positive_result prefix out )) ,
  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
  **  (IntArray.undef_seg data out_size l_size_pre )
|--
  “ ((Znth i src 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (src = (app (prefix) (suffix))) ” 
  &&  “ (i = (Zlength (prefix))) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= i) ” 
  &&  “ (out_size = (Zlength (out))) ” 
  &&  “ (get_positive_result prefix out ) ”
  &&  (((data + (out_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre src )
  **  ((out_data_pre) # Ptr  |->_)
  **  (IntArray.seg data 0 out_size out )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p030_get_positive_safety_wit_1 : p030_get_positive_safety_wit_1.
Axiom proof_of_p030_get_positive_safety_wit_2 : p030_get_positive_safety_wit_2.
Axiom proof_of_p030_get_positive_safety_wit_3 : p030_get_positive_safety_wit_3.
Axiom proof_of_p030_get_positive_safety_wit_4 : p030_get_positive_safety_wit_4.
Axiom proof_of_p030_get_positive_safety_wit_5 : p030_get_positive_safety_wit_5.
Axiom proof_of_p030_get_positive_safety_wit_6 : p030_get_positive_safety_wit_6.
Axiom proof_of_p030_get_positive_safety_wit_7 : p030_get_positive_safety_wit_7.
Axiom proof_of_p030_get_positive_safety_wit_8 : p030_get_positive_safety_wit_8.
Axiom proof_of_p030_get_positive_safety_wit_9 : p030_get_positive_safety_wit_9.
Axiom proof_of_p030_get_positive_safety_wit_10 : p030_get_positive_safety_wit_10.
Axiom proof_of_p030_get_positive_safety_wit_11 : p030_get_positive_safety_wit_11.
Axiom proof_of_p030_get_positive_safety_wit_12 : p030_get_positive_safety_wit_12.
Axiom proof_of_p030_get_positive_safety_wit_13 : p030_get_positive_safety_wit_13.
Axiom proof_of_p030_get_positive_safety_wit_14 : p030_get_positive_safety_wit_14.
Axiom proof_of_p030_get_positive_entail_wit_1 : p030_get_positive_entail_wit_1.
Axiom proof_of_p030_get_positive_entail_wit_2_1 : p030_get_positive_entail_wit_2_1.
Axiom proof_of_p030_get_positive_entail_wit_2_2 : p030_get_positive_entail_wit_2_2.
Axiom proof_of_p030_get_positive_return_wit_1 : p030_get_positive_return_wit_1.
Axiom proof_of_p030_get_positive_return_wit_2 : p030_get_positive_return_wit_2.
Axiom proof_of_p030_get_positive_return_wit_3 : p030_get_positive_return_wit_3.
Axiom proof_of_p030_get_positive_partial_solve_wit_1_pure : p030_get_positive_partial_solve_wit_1_pure.
Axiom proof_of_p030_get_positive_partial_solve_wit_1 : p030_get_positive_partial_solve_wit_1.
Axiom proof_of_p030_get_positive_partial_solve_wit_2 : p030_get_positive_partial_solve_wit_2.
Axiom proof_of_p030_get_positive_partial_solve_wit_3 : p030_get_positive_partial_solve_wit_3.
Axiom proof_of_p030_get_positive_partial_solve_wit_4 : p030_get_positive_partial_solve_wit_4.

End VC_Correct.
