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
Require Import SimpleC.EE.CAV.verify_20260623_135038v_p014_all_prefixes.p014_all_prefixes.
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

(*----- Function copy_prefix -----*)

Definition copy_prefix_safety_wit_1 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_pre)
  **  (CharArray.undef_full dst_pre (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_prefix_safety_wit_2 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) (j: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre (j + 1 ) (app ((sublist (0) (j) (l))) ((cons ((Znth j (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg dst_pre (j + 1 ) (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition copy_prefix_entail_wit_1 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ”
  &&  (CharArray.undef_full dst_pre (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg dst_pre 0 (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition copy_prefix_entail_wit_2 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) (j: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre (j + 1 ) (app ((sublist (0) (j) (l))) ((cons ((Znth j (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg dst_pre (j + 1 ) (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre (j + 1 ) (sublist (0) ((j + 1 )) (l)) )
  **  (CharArray.undef_seg dst_pre (j + 1 ) (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition copy_prefix_return_wit_1 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) (j: Z) ,
  “ (j > count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre j (sublist (0) (j) (l)) )
  **  (CharArray.undef_seg dst_pre j (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (CharArray.full dst_pre (count_pre + 1 ) (sublist (0) ((count_pre + 1 )) (l)) )
  **  (CharArray.undef_seg dst_pre (count_pre + 1 ) (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition copy_prefix_partial_solve_wit_1 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) (j: Z) ,
  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (CharArray.full dst_pre j (sublist (0) (j) (l)) )
  **  (CharArray.undef_seg dst_pre j (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (((src_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i src_pre j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full dst_pre j (sublist (0) (j) (l)) )
  **  (CharArray.undef_seg dst_pre j (count_pre + 2 ) )
.

Definition copy_prefix_partial_solve_wit_2 := 
forall (count_pre: Z) (src_pre: Z) (dst_pre: Z) (n: Z) (l: (@list Z)) (j: Z) ,
  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full dst_pre j (sublist (0) (j) (l)) )
  **  (CharArray.undef_seg dst_pre j (count_pre + 2 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (j <= count_pre) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (count_pre < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (count_pre + 1 )) ”
  &&  (((dst_pre + (j * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i dst_pre j j (count_pre + 2 ) )
  **  (CharArray.full src_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full dst_pre j (sublist (0) (j) (l)) )
.

(*----- Function p014_all_prefixes -----*)

Definition p014_all_prefixes_safety_wit_1 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ ((0 < retval) -> (retval_2 <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (PtrArray.undef_full retval_2 retval )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p014_all_prefixes_safety_wit_2 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "buf" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition p014_all_prefixes_safety_wit_3 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "buf" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p014_all_prefixes_safety_wit_4 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p014_all_prefixes_safety_wit_5 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p014_all_prefixes_safety_wit_6 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p014_all_prefixes_safety_wit_7 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval ((i + 1 ) + 1 ) (app ((sublist (0) ((i + 1 )) (l))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval ((i + 1 ) + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p014_all_prefixes_entail_wit_1 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ ((0 < retval_2) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval_2 = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (PtrArray.undef_full retval retval_2 )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval_2)
  **  ((out_size_pre) # Int  |-> retval_2)
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n) ”
  &&  ((( &( "len" ) )) # Int  |-> n)
  **  (store_all_prefixes retval (sublist (0) (0) (l)) )
  **  (PtrArray.undef_seg retval 0 n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p014_all_prefixes_entail_wit_2 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval ((i + 1 ) + 1 ) (app ((sublist (0) ((i + 1 )) (l))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg retval ((i + 1 ) + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ”
  &&  (store_all_prefixes res (sublist (0) ((i + 1 )) (l)) )
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p014_all_prefixes_return_wit_1 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((0 < n) -> (res <> 0)) ”
  &&  ((out_size_pre) # Int  |-> n)
  **  (store_all_prefixes res l )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p014_all_prefixes_partial_solve_wit_1_pure := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p014_all_prefixes_partial_solve_wit_1_aux := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((out_size_pre) # Int  |-> old_size)
.

Definition p014_all_prefixes_partial_solve_wit_1 := p014_all_prefixes_partial_solve_wit_1_pure -> p014_all_prefixes_partial_solve_wit_1_aux.

Definition p014_all_prefixes_partial_solve_wit_2_pure := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "res" ) )) # Ptr  |->_)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ”
.

Definition p014_all_prefixes_partial_solve_wit_2_aux := 
forall (out_size_pre: Z) (str_pre: Z) (old_size: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((out_size_pre) # Int  |-> old_size)
|--
  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((out_size_pre) # Int  |-> old_size)
.

Definition p014_all_prefixes_partial_solve_wit_2 := p014_all_prefixes_partial_solve_wit_2_pure -> p014_all_prefixes_partial_solve_wit_2_aux.

Definition p014_all_prefixes_partial_solve_wit_3_pure := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  ((( &( "buf" ) )) # Ptr  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 2 )) ” 
  &&  “ ((i + 2 ) < INT_MAX) ”
.

Definition p014_all_prefixes_partial_solve_wit_3_aux := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 2 )) ” 
  &&  “ ((i + 2 ) < INT_MAX) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p014_all_prefixes_partial_solve_wit_3 := p014_all_prefixes_partial_solve_wit_3_pure -> p014_all_prefixes_partial_solve_wit_3_aux.

Definition p014_all_prefixes_partial_solve_wit_4 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.undef_full retval (i + 2 ) )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  (PtrArray.undef_seg res i n )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((res + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p014_all_prefixes_partial_solve_wit_5_pure := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  ((( &( "buf" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out_size" ) )) # Ptr  |-> out_size_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (n < (INT_MAX - 1 )) ”
.

Definition p014_all_prefixes_partial_solve_wit_5_aux := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (CharArray.undef_full retval (i + 2 ) )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (n < (INT_MAX - 1 )) ” 
  &&  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.undef_full retval (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
.

Definition p014_all_prefixes_partial_solve_wit_5 := p014_all_prefixes_partial_solve_wit_5_pure -> p014_all_prefixes_partial_solve_wit_5_aux.

Definition p014_all_prefixes_partial_solve_wit_6 := 
forall (out_size_pre: Z) (str_pre: Z) (n: Z) (l: (@list Z)) (res: Z) (i: Z) (retval: Z) ,
  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (CharArray.full retval (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg retval (i + 1 ) (i + 2 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((0 < (i + 2 )) -> (retval <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ”
  &&  (((retval + ((i + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval (i + 1 ) (i + 1 ) (i + 2 ) )
  **  (CharArray.full retval (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (((res + (i * sizeof(PTR) ) )) # Ptr  |-> retval)
  **  (PtrArray.undef_seg res (i + 1 ) n )
  **  (store_all_prefixes res (sublist (0) (i) (l)) )
  **  ((out_size_pre) # Int  |-> n)
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_copy_prefix_safety_wit_1 : copy_prefix_safety_wit_1.
Axiom proof_of_copy_prefix_safety_wit_2 : copy_prefix_safety_wit_2.
Axiom proof_of_copy_prefix_entail_wit_1 : copy_prefix_entail_wit_1.
Axiom proof_of_copy_prefix_entail_wit_2 : copy_prefix_entail_wit_2.
Axiom proof_of_copy_prefix_return_wit_1 : copy_prefix_return_wit_1.
Axiom proof_of_copy_prefix_partial_solve_wit_1 : copy_prefix_partial_solve_wit_1.
Axiom proof_of_copy_prefix_partial_solve_wit_2 : copy_prefix_partial_solve_wit_2.
Axiom proof_of_p014_all_prefixes_safety_wit_1 : p014_all_prefixes_safety_wit_1.
Axiom proof_of_p014_all_prefixes_safety_wit_2 : p014_all_prefixes_safety_wit_2.
Axiom proof_of_p014_all_prefixes_safety_wit_3 : p014_all_prefixes_safety_wit_3.
Axiom proof_of_p014_all_prefixes_safety_wit_4 : p014_all_prefixes_safety_wit_4.
Axiom proof_of_p014_all_prefixes_safety_wit_5 : p014_all_prefixes_safety_wit_5.
Axiom proof_of_p014_all_prefixes_safety_wit_6 : p014_all_prefixes_safety_wit_6.
Axiom proof_of_p014_all_prefixes_safety_wit_7 : p014_all_prefixes_safety_wit_7.
Axiom proof_of_p014_all_prefixes_entail_wit_1 : p014_all_prefixes_entail_wit_1.
Axiom proof_of_p014_all_prefixes_entail_wit_2 : p014_all_prefixes_entail_wit_2.
Axiom proof_of_p014_all_prefixes_return_wit_1 : p014_all_prefixes_return_wit_1.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_1_pure : p014_all_prefixes_partial_solve_wit_1_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_1 : p014_all_prefixes_partial_solve_wit_1.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_2_pure : p014_all_prefixes_partial_solve_wit_2_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_2 : p014_all_prefixes_partial_solve_wit_2.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_3_pure : p014_all_prefixes_partial_solve_wit_3_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_3 : p014_all_prefixes_partial_solve_wit_3.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_4 : p014_all_prefixes_partial_solve_wit_4.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_5_pure : p014_all_prefixes_partial_solve_wit_5_pure.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_5 : p014_all_prefixes_partial_solve_wit_5.
Axiom proof_of_p014_all_prefixes_partial_solve_wit_6 : p014_all_prefixes_partial_solve_wit_6.

End VC_Correct.
