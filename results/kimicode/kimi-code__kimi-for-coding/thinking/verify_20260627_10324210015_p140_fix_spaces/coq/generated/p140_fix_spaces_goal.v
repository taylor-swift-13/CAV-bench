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
Require Import p140_fix_spaces.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function write_underscores -----*)

Definition write_underscores_safety_wit_1 := 
forall (count_pre: Z) (k_pre: Z) (res_pre: Z) (out_l: (@list Z)) (n: Z) ,
  “ (0 <= count_pre) ” 
  &&  “ (count_pre <= 2) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ ((k_pre + count_pre ) <= n) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res_pre)
  **  (CharArray.full res_pre k_pre out_l )
  **  (CharArray.undef_seg res_pre k_pre (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition write_underscores_safety_wit_2 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k (app (out_l2) ((repeat_Z (95) (j)))) )
  **  (CharArray.undef_seg res k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition write_underscores_safety_wit_3 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res (k + 1 ) (app ((app (out_l2) ((repeat_Z (95) (j))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (n + 1 ) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition write_underscores_safety_wit_4 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res (k + 1 ) (app ((app (out_l2) ((repeat_Z (95) (j))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (n + 1 ) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition write_underscores_safety_wit_5 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res (k + 1 ) (app ((app (out_l2) ((repeat_Z (95) (j))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (n + 1 ) )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition write_underscores_entail_wit_1 := 
forall (count_pre: Z) (k_pre: Z) (res_pre: Z) (out_l: (@list Z)) (n: Z) ,
  “ (0 <= count_pre) ” 
  &&  “ (count_pre <= 2) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ ((k_pre + count_pre ) <= n) ”
  &&  (CharArray.full res_pre k_pre out_l )
  **  (CharArray.undef_seg res_pre k_pre (n + 1 ) )
|--
  EX (out_l2: (@list Z)) ,
  “ (count_pre <= 2) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k_pre <= n) ” 
  &&  “ (k_pre = ((Zlength (out_l2)) + 0 )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res_pre k_pre (app (out_l2) ((repeat_Z (95) (0)))) )
  **  (CharArray.undef_seg res_pre k_pre (n + 1 ) )
.

Definition write_underscores_entail_wit_2 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2_2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2_2)) + j )) ” 
  &&  “ (out_l2_2 = out_l) ”
  &&  (CharArray.full res (k + 1 ) (app ((app (out_l2_2) ((repeat_Z (95) (j))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (n + 1 ) )
|--
  EX (out_l2: (@list Z)) ,
  “ (count <= 2) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= count) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ ((k + 1 ) = ((Zlength (out_l2)) + (j + 1 ) )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((repeat_Z (95) ((j + 1 ))))) )
  **  (CharArray.undef_seg res (k + 1 ) (n + 1 ) )
.

Definition write_underscores_return_wit_1 := 
forall (count_pre: Z) (k_pre: Z) (res_pre: Z) (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j >= count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res k (app (out_l2) ((repeat_Z (95) (j)))) )
  **  (CharArray.undef_seg res k (n + 1 ) )
|--
  “ (k = (k_pre + count_pre )) ”
  &&  (CharArray.full res_pre k (app (out_l) ((repeat_Z (95) (count_pre)))) )
  **  (CharArray.undef_seg res_pre k (n + 1 ) )
.

Definition write_underscores_partial_solve_wit_1 := 
forall (out_l: (@list Z)) (n: Z) (res: Z) (out_l2: (@list Z)) (k: Z) (j: Z) (count: Z) ,
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (CharArray.full res k (app (out_l2) ((repeat_Z (95) (j)))) )
  **  (CharArray.undef_seg res k (n + 1 ) )
|--
  “ (j < count) ” 
  &&  “ (count <= 2) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= count) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (k = ((Zlength (out_l2)) + j )) ” 
  &&  “ (out_l2 = out_l) ”
  &&  (((res + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res k k (n + 1 ) )
  **  (CharArray.full res k (app (out_l2) ((repeat_Z (95) (j)))) )
.

(*----- Function p140_fix_spaces -----*)

Definition p140_fix_spaces_safety_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "res" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "res" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "spacelen" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res ((k + 1 ) + 1 ) (app ((app (out_l2) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res ((k + 1 ) + 1 ) (app ((app (out_l2) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (2))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (2))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (1))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (1))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (1))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (retval + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (2))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (retval + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res ((k + 1 ) + 1 ) (app ((app (out_l2) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> retval)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_entail_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) <= 0) ” 
  &&  “ (0 = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (0) (l))) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 out_l2 )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2_2))) ” 
  &&  “ (out_l2_2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2_2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ ((k + (spacelen + 1 ) ) <= (i + 1 )) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2_2))) ” 
  &&  “ (out_l2_2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (((k + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ ((k + 1 ) = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (k + 1 ) out_l2 )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2_2))) ” 
  &&  “ (out_l2_2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res ((k + 1 ) + 1 ) (app ((app (out_l2_2) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((((k + 1 ) + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res ((k + 1 ) + 1 ) out_l2 )
  **  (CharArray.undef_seg res ((k + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2_2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2_2))) ” 
  &&  “ (out_l2_2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2_2) ((repeat_Z (95) (2))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (((retval + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ ((retval + 1 ) = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (retval + 1 ) out_l2 )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2_2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2_2))) ” 
  &&  “ (out_l2_2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2_2) ((repeat_Z (95) (1))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (retval + 1 )) ” 
  &&  “ ((retval + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (((retval + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ ((retval + 1 ) = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (retval + 1 ) out_l2 )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k_3 + spacelen ) <= i) ” 
  &&  “ (k_3 = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k_3 + 1 ) (app (out_l2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (k_3 + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (out_len + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) ,
  “ (0 <= (k_3 + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k_3 + spacelen ) <= i) ” 
  &&  “ (k_3 = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res ((k_3 + 1 ) + 1 ) (app ((app (out_l2) ((cons (45) (nil))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res ((k_3 + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (out_len + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k_3: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k_3 + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k_3 + spacelen ) <= i) ” 
  &&  “ (k_3 = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (2))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (out_len + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k_3: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (0 <= retval) ” 
  &&  “ (retval = (k_3 + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k_3 + spacelen ) <= i) ” 
  &&  “ (k_3 = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (retval + 1 ) (app ((app (out_l2) ((repeat_Z (95) (1))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (retval + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg res (out_len + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_1_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p140_fix_spaces_partial_solve_wit_1_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_1 := p140_fix_spaces_partial_solve_wit_1_pure -> p140_fix_spaces_partial_solve_wit_1_aux.

Definition p140_fix_spaces_partial_solve_wit_2_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "res" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p140_fix_spaces_partial_solve_wit_2_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_2 := p140_fix_spaces_partial_solve_wit_2_pure -> p140_fix_spaces_partial_solve_wit_2_aux.

Definition p140_fix_spaces_partial_solve_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 1 ) <= len) ”
.

Definition p140_fix_spaces_partial_solve_wit_4_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := p140_fix_spaces_partial_solve_wit_4_pure -> p140_fix_spaces_partial_solve_wit_4_aux.

Definition p140_fix_spaces_partial_solve_wit_5_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 2) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 2 ) <= len) ”
.

Definition p140_fix_spaces_partial_solve_wit_5_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 2) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_5 := p140_fix_spaces_partial_solve_wit_5_pure -> p140_fix_spaces_partial_solve_wit_5_aux.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (retval * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res retval retval (len + 1 ) )
  **  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (retval * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res retval retval (len + 1 ) )
  **  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
.

Definition p140_fix_spaces_partial_solve_wit_11_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 1 ) <= len) ”
.

Definition p140_fix_spaces_partial_solve_wit_11_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 1) ” 
  &&  “ (1 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_11 := p140_fix_spaces_partial_solve_wit_11_pure -> p140_fix_spaces_partial_solve_wit_11_aux.

Definition p140_fix_spaces_partial_solve_wit_12_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "res" ) )) # Ptr  |-> res)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 2) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 2 ) <= len) ”
.

Definition p140_fix_spaces_partial_solve_wit_12_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= 2) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_12 := p140_fix_spaces_partial_solve_wit_12_pure -> p140_fix_spaces_partial_solve_wit_12_aux.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
.

Definition p140_fix_spaces_partial_solve_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
  **  (CharArray.undef_seg res k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full res k out_l2 )
.

Definition p140_fix_spaces_partial_solve_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (out_l2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg res (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full res (k + 1 ) (app (out_l2) ((cons (45) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 2 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (retval * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res retval retval (len + 1 ) )
  **  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (2)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (res: Z) (spacelen: Z) (k: Z) (i: Z) (out_l2: (@list Z)) (retval: Z) ,
  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.undef_seg res retval (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= retval) ” 
  &&  “ (retval = (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l2))) ” 
  &&  “ (out_l2 = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (res <> 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (((res + (retval * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i res retval retval (len + 1 ) )
  **  (CharArray.full res retval (app (out_l2) ((repeat_Z (95) (1)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_write_underscores_safety_wit_1 : write_underscores_safety_wit_1.
Axiom proof_of_write_underscores_safety_wit_2 : write_underscores_safety_wit_2.
Axiom proof_of_write_underscores_safety_wit_3 : write_underscores_safety_wit_3.
Axiom proof_of_write_underscores_safety_wit_4 : write_underscores_safety_wit_4.
Axiom proof_of_write_underscores_safety_wit_5 : write_underscores_safety_wit_5.
Axiom proof_of_write_underscores_entail_wit_1 : write_underscores_entail_wit_1.
Axiom proof_of_write_underscores_entail_wit_2 : write_underscores_entail_wit_2.
Axiom proof_of_write_underscores_return_wit_1 : write_underscores_return_wit_1.
Axiom proof_of_write_underscores_partial_solve_wit_1 : write_underscores_partial_solve_wit_1.
Axiom proof_of_p140_fix_spaces_safety_wit_1 : p140_fix_spaces_safety_wit_1.
Axiom proof_of_p140_fix_spaces_safety_wit_2 : p140_fix_spaces_safety_wit_2.
Axiom proof_of_p140_fix_spaces_safety_wit_3 : p140_fix_spaces_safety_wit_3.
Axiom proof_of_p140_fix_spaces_safety_wit_4 : p140_fix_spaces_safety_wit_4.
Axiom proof_of_p140_fix_spaces_safety_wit_5 : p140_fix_spaces_safety_wit_5.
Axiom proof_of_p140_fix_spaces_safety_wit_6 : p140_fix_spaces_safety_wit_6.
Axiom proof_of_p140_fix_spaces_safety_wit_7 : p140_fix_spaces_safety_wit_7.
Axiom proof_of_p140_fix_spaces_safety_wit_8 : p140_fix_spaces_safety_wit_8.
Axiom proof_of_p140_fix_spaces_safety_wit_9 : p140_fix_spaces_safety_wit_9.
Axiom proof_of_p140_fix_spaces_safety_wit_10 : p140_fix_spaces_safety_wit_10.
Axiom proof_of_p140_fix_spaces_safety_wit_11 : p140_fix_spaces_safety_wit_11.
Axiom proof_of_p140_fix_spaces_safety_wit_12 : p140_fix_spaces_safety_wit_12.
Axiom proof_of_p140_fix_spaces_safety_wit_13 : p140_fix_spaces_safety_wit_13.
Axiom proof_of_p140_fix_spaces_safety_wit_14 : p140_fix_spaces_safety_wit_14.
Axiom proof_of_p140_fix_spaces_safety_wit_15 : p140_fix_spaces_safety_wit_15.
Axiom proof_of_p140_fix_spaces_safety_wit_16 : p140_fix_spaces_safety_wit_16.
Axiom proof_of_p140_fix_spaces_safety_wit_17 : p140_fix_spaces_safety_wit_17.
Axiom proof_of_p140_fix_spaces_safety_wit_18 : p140_fix_spaces_safety_wit_18.
Axiom proof_of_p140_fix_spaces_safety_wit_19 : p140_fix_spaces_safety_wit_19.
Axiom proof_of_p140_fix_spaces_safety_wit_20 : p140_fix_spaces_safety_wit_20.
Axiom proof_of_p140_fix_spaces_safety_wit_21 : p140_fix_spaces_safety_wit_21.
Axiom proof_of_p140_fix_spaces_safety_wit_22 : p140_fix_spaces_safety_wit_22.
Axiom proof_of_p140_fix_spaces_safety_wit_23 : p140_fix_spaces_safety_wit_23.
Axiom proof_of_p140_fix_spaces_safety_wit_24 : p140_fix_spaces_safety_wit_24.
Axiom proof_of_p140_fix_spaces_safety_wit_25 : p140_fix_spaces_safety_wit_25.
Axiom proof_of_p140_fix_spaces_safety_wit_26 : p140_fix_spaces_safety_wit_26.
Axiom proof_of_p140_fix_spaces_safety_wit_27 : p140_fix_spaces_safety_wit_27.
Axiom proof_of_p140_fix_spaces_safety_wit_28 : p140_fix_spaces_safety_wit_28.
Axiom proof_of_p140_fix_spaces_safety_wit_29 : p140_fix_spaces_safety_wit_29.
Axiom proof_of_p140_fix_spaces_safety_wit_30 : p140_fix_spaces_safety_wit_30.
Axiom proof_of_p140_fix_spaces_safety_wit_31 : p140_fix_spaces_safety_wit_31.
Axiom proof_of_p140_fix_spaces_safety_wit_32 : p140_fix_spaces_safety_wit_32.
Axiom proof_of_p140_fix_spaces_safety_wit_33 : p140_fix_spaces_safety_wit_33.
Axiom proof_of_p140_fix_spaces_safety_wit_34 : p140_fix_spaces_safety_wit_34.
Axiom proof_of_p140_fix_spaces_safety_wit_35 : p140_fix_spaces_safety_wit_35.
Axiom proof_of_p140_fix_spaces_safety_wit_36 : p140_fix_spaces_safety_wit_36.
Axiom proof_of_p140_fix_spaces_safety_wit_37 : p140_fix_spaces_safety_wit_37.
Axiom proof_of_p140_fix_spaces_safety_wit_38 : p140_fix_spaces_safety_wit_38.
Axiom proof_of_p140_fix_spaces_safety_wit_39 : p140_fix_spaces_safety_wit_39.
Axiom proof_of_p140_fix_spaces_safety_wit_40 : p140_fix_spaces_safety_wit_40.
Axiom proof_of_p140_fix_spaces_safety_wit_41 : p140_fix_spaces_safety_wit_41.
Axiom proof_of_p140_fix_spaces_safety_wit_42 : p140_fix_spaces_safety_wit_42.
Axiom proof_of_p140_fix_spaces_safety_wit_43 : p140_fix_spaces_safety_wit_43.
Axiom proof_of_p140_fix_spaces_safety_wit_44 : p140_fix_spaces_safety_wit_44.
Axiom proof_of_p140_fix_spaces_safety_wit_45 : p140_fix_spaces_safety_wit_45.
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Axiom proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Axiom proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Axiom proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Axiom proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
Axiom proof_of_p140_fix_spaces_return_wit_2 : p140_fix_spaces_return_wit_2.
Axiom proof_of_p140_fix_spaces_return_wit_3 : p140_fix_spaces_return_wit_3.
Axiom proof_of_p140_fix_spaces_return_wit_4 : p140_fix_spaces_return_wit_4.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1_pure : p140_fix_spaces_partial_solve_wit_1_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1 : p140_fix_spaces_partial_solve_wit_1.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2_pure : p140_fix_spaces_partial_solve_wit_2_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2 : p140_fix_spaces_partial_solve_wit_2.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_3 : p140_fix_spaces_partial_solve_wit_3.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_4_pure : p140_fix_spaces_partial_solve_wit_4_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_4 : p140_fix_spaces_partial_solve_wit_4.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_5_pure : p140_fix_spaces_partial_solve_wit_5_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_5 : p140_fix_spaces_partial_solve_wit_5.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_6 : p140_fix_spaces_partial_solve_wit_6.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_7 : p140_fix_spaces_partial_solve_wit_7.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_8 : p140_fix_spaces_partial_solve_wit_8.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_9 : p140_fix_spaces_partial_solve_wit_9.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_10 : p140_fix_spaces_partial_solve_wit_10.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_11_pure : p140_fix_spaces_partial_solve_wit_11_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_11 : p140_fix_spaces_partial_solve_wit_11.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_12_pure : p140_fix_spaces_partial_solve_wit_12_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_12 : p140_fix_spaces_partial_solve_wit_12.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_13 : p140_fix_spaces_partial_solve_wit_13.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_14 : p140_fix_spaces_partial_solve_wit_14.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_15 : p140_fix_spaces_partial_solve_wit_15.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_16 : p140_fix_spaces_partial_solve_wit_16.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_17 : p140_fix_spaces_partial_solve_wit_17.

End VC_Correct.
