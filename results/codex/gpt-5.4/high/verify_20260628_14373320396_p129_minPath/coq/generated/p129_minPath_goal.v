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
Require Import p129_minPath.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

(*----- Function minPath -----*)

Definition minPath_safety_wit_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_4 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out: Z) (data: Z) (i: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_8 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (i: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_9 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
).

Definition minPath_safety_wit_9_split_goal_1 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ”
.

Definition minPath_safety_wit_9_split_goal_2 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((INT_MIN) <= (n * n )) ”
.

Definition minPath_safety_wit_10 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_11 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_12 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_13 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_14 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_15 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_16 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_17 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_18 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_19 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_20 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_21 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_22 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_23 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_24 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_25 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_26 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_27 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_28 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_29 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_30 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_31 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_32 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_33 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (min_neighbor_state_129 rows n x y min )) (PreH17 : (0 <= t)) (PreH18 : (t <= k)) (PreH19 : (output_prefix_129 k min t output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_34 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (min_neighbor_state_129 rows n x y min )) (PreH17 : (0 <= t)) (PreH18 : (t <= k)) (PreH19 : (output_prefix_129 k min t output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_35 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (min_neighbor_state_129 rows n x y min )) (PreH17 : (0 <= t)) (PreH18 : (t <= k)) (PreH19 : (output_prefix_129 k min t output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_36 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l )) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_37 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_38 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_l) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_entail_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full retval_2 k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full retval_2 k_pre )
).

Definition minPath_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
.

Definition minPath_entail_wit_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  (IntArray.undef_full retval_2 k_pre )
.

Definition minPath_entail_wit_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
.

Definition minPath_entail_wit_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (out: Z) (data: Z) (i: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr_2 rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_4_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr_2 rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
.

Definition minPath_entail_wit_4_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr_2 rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
.

Definition minPath_entail_wit_4_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_5 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_5_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
.

Definition minPath_entail_wit_5_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_5_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (i: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_7 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_7_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ”
.

Definition minPath_entail_wit_7_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_7_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : (problem_129_pre_z rows k_pre )) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH13 : (0 <= i)) (PreH14 : (i <= n_pre)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_8 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_3 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_3 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_3 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_3 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_8_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_3 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_3 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
.

Definition minPath_entail_wit_8_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : (problem_129_pre_z rows k )) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_3 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_3 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_9 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid_pre n (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= min) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_9_split_goal_2 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (min <= (n * n )) ”
.

Definition minPath_entail_wit_9_split_goal_3 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= min) ”
.

Definition minPath_entail_wit_9_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_10_1 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_10_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
.

Definition minPath_entail_wit_10_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_10_2 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_10_3 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_11 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid_pre n (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= min) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_11_split_goal_2 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (min <= (n * n )) ”
.

Definition minPath_entail_wit_11_split_goal_3 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= min) ”
.

Definition minPath_entail_wit_11_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_12_1 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_12_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
.

Definition minPath_entail_wit_12_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_12_2 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_12_3 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_13 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid_pre n x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= min) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_13_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_13_split_goal_2 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (min <= (n * n )) ”
.

Definition minPath_entail_wit_13_split_goal_3 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= min) ”
.

Definition minPath_entail_wit_13_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y > 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_14_1 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_14_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
.

Definition minPath_entail_wit_14_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_14_2 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_14_3 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_15 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid_pre n x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= min) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_15_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_15_split_goal_2 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (min <= (n * n )) ”
.

Definition minPath_entail_wit_15_split_goal_3 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= min) ”
.

Definition minPath_entail_wit_15_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (y < (n - 1 ))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH13 : (0 <= x)) (PreH14 : (x < n)) (PreH15 : (0 <= y)) (PreH16 : (y < n)) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_16_1 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_16_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_16_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_16_2 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_16_3 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (out: Z)  (k: Z) ,
  “ (grid = grid_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_17 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (min_neighbor_state_129 rows n x y min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.undef_full data k )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (output_prefix_129 k min 0 output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 0 output_l )
  **  (IntArray.undef_seg data 0 k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min 0 (@nil Z) ) ”
  &&  emp
).

Definition minPath_entail_wit_17_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < n)) -> ((Zlength ((Znth r_2 rows __default__List_Z))) = n))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min 0 (@nil Z) ) ”
.

Definition minPath_entail_wit_18_1 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 (t + 1 ) output_l )
  **  (IntArray.undef_seg data (t + 1 ) k )
) \/
(
forall (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_18_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_l_2) ((cons (1) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_18_2 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_l_2) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 (t + 1 ) output_l )
  **  (IntArray.undef_seg data (t + 1 ) k )
) \/
(
forall (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_l_2) ((cons (min) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_18_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_l_2) ((cons (min) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_19 := 
(
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : (t >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (min_neighbor_state_129 rows n x y min )) (PreH17 : (0 <= t)) (PreH18 : (t <= k)) (PreH19 : (output_prefix_129 k min t output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l_2 )
  **  (IntArray.undef_seg data t k )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (t = k) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (problem_129_spec_z rows k output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.full data k output_l )
) \/
(
forall (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : (t >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : (min_neighbor_state_129 rows n x y min )) (PreH17 : (0 <= t)) (PreH18 : (t <= k)) (PreH19 : (output_prefix_129 k min t output_l_2 )) ,
  (IntArray.seg data 0 t output_l_2 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (t = k) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (problem_129_spec_z rows k output_l ) ”
  &&  (IntArray.full data k output_l )
).

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (out: Z) (t: Z) (k: Z) (x: Z) (n: Z) (y: Z) (min: Z) (data_2: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (t = k)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (problem_129_spec_z rows k output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data_2 k output_l_2 )
|--
  EX (data: Z)  (output_l: (@list Z))  (minv: Z) ,
  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data k_pre output_l )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (out: Z) (t: Z) (k: Z) (x: Z) (n: Z) (y: Z) (min: Z) (data_2: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (t = k)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (problem_129_spec_z rows k output_l_2 )) ,
  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data_2 k output_l_2 )
|--
  EX (output_l: (@list Z))  (minv: Z) ,
  “ (k = k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data_2 k_pre output_l )
).

Definition minPath_partial_solve_wit_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : (problem_129_pre_z rows k_pre )) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_partial_solve_wit_2_pure := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : (problem_129_pre_z rows k_pre )) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ”
.

Definition minPath_partial_solve_wit_2_aux := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : (problem_129_pre_z rows k_pre )) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_partial_solve_wit_2 := minPath_partial_solve_wit_2_pure -> minPath_partial_solve_wit_2_aux.

Definition minPath_partial_solve_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (y: Z) (x: Z) (j: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (j < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i j x y ) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_4 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_5 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_6 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_7 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_8 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_9 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (x: Z) (n: Z) (y: Z) (min: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_12 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ ((t % ( 2 ) ) = 0) ” 
  &&  “ (t < k) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (output_prefix_129 k min t output_l ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
.

Definition minPath_partial_solve_wit_13 := 
forall (grid_pre: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (min: Z) (y: Z) (x: Z) (data: Z) (out: Z) (k: Z) (n: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : (0 <= x)) (PreH13 : (x < n)) (PreH14 : (0 <= y)) (PreH15 : (y < n)) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : (min_neighbor_state_129 rows n x y min )) (PreH18 : (0 <= t)) (PreH19 : (t <= k)) (PreH20 : (output_prefix_129 k min t output_l )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
  **  (IntArray.undef_seg data t k )
|--
  “ ((t % ( 2 ) ) <> 0) ” 
  &&  “ (t < k) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (output_prefix_129 k min t output_l ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid_pre n rows )
  **  (IntArray.seg data 0 t output_l )
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_minPath_safety_wit_1 : minPath_safety_wit_1.
Axiom proof_of_minPath_safety_wit_2 : minPath_safety_wit_2.
Axiom proof_of_minPath_safety_wit_3 : minPath_safety_wit_3.
Axiom proof_of_minPath_safety_wit_4 : minPath_safety_wit_4.
Axiom proof_of_minPath_safety_wit_5 : minPath_safety_wit_5.
Axiom proof_of_minPath_safety_wit_6 : minPath_safety_wit_6.
Axiom proof_of_minPath_safety_wit_7 : minPath_safety_wit_7.
Axiom proof_of_minPath_safety_wit_8 : minPath_safety_wit_8.
Axiom proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Axiom proof_of_minPath_safety_wit_10 : minPath_safety_wit_10.
Axiom proof_of_minPath_safety_wit_11 : minPath_safety_wit_11.
Axiom proof_of_minPath_safety_wit_12 : minPath_safety_wit_12.
Axiom proof_of_minPath_safety_wit_13 : minPath_safety_wit_13.
Axiom proof_of_minPath_safety_wit_14 : minPath_safety_wit_14.
Axiom proof_of_minPath_safety_wit_15 : minPath_safety_wit_15.
Axiom proof_of_minPath_safety_wit_16 : minPath_safety_wit_16.
Axiom proof_of_minPath_safety_wit_17 : minPath_safety_wit_17.
Axiom proof_of_minPath_safety_wit_18 : minPath_safety_wit_18.
Axiom proof_of_minPath_safety_wit_19 : minPath_safety_wit_19.
Axiom proof_of_minPath_safety_wit_20 : minPath_safety_wit_20.
Axiom proof_of_minPath_safety_wit_21 : minPath_safety_wit_21.
Axiom proof_of_minPath_safety_wit_22 : minPath_safety_wit_22.
Axiom proof_of_minPath_safety_wit_23 : minPath_safety_wit_23.
Axiom proof_of_minPath_safety_wit_24 : minPath_safety_wit_24.
Axiom proof_of_minPath_safety_wit_25 : minPath_safety_wit_25.
Axiom proof_of_minPath_safety_wit_26 : minPath_safety_wit_26.
Axiom proof_of_minPath_safety_wit_27 : minPath_safety_wit_27.
Axiom proof_of_minPath_safety_wit_28 : minPath_safety_wit_28.
Axiom proof_of_minPath_safety_wit_29 : minPath_safety_wit_29.
Axiom proof_of_minPath_safety_wit_30 : minPath_safety_wit_30.
Axiom proof_of_minPath_safety_wit_31 : minPath_safety_wit_31.
Axiom proof_of_minPath_safety_wit_32 : minPath_safety_wit_32.
Axiom proof_of_minPath_safety_wit_33 : minPath_safety_wit_33.
Axiom proof_of_minPath_safety_wit_34 : minPath_safety_wit_34.
Axiom proof_of_minPath_safety_wit_35 : minPath_safety_wit_35.
Axiom proof_of_minPath_safety_wit_36 : minPath_safety_wit_36.
Axiom proof_of_minPath_safety_wit_37 : minPath_safety_wit_37.
Axiom proof_of_minPath_safety_wit_38 : minPath_safety_wit_38.
Axiom proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Axiom proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Axiom proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Axiom proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Axiom proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Axiom proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Axiom proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Axiom proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Axiom proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Axiom proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Axiom proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Axiom proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Axiom proof_of_minPath_entail_wit_10_3 : minPath_entail_wit_10_3.
Axiom proof_of_minPath_entail_wit_11 : minPath_entail_wit_11.
Axiom proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Axiom proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Axiom proof_of_minPath_entail_wit_12_3 : minPath_entail_wit_12_3.
Axiom proof_of_minPath_entail_wit_13 : minPath_entail_wit_13.
Axiom proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Axiom proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Axiom proof_of_minPath_entail_wit_14_3 : minPath_entail_wit_14_3.
Axiom proof_of_minPath_entail_wit_15 : minPath_entail_wit_15.
Axiom proof_of_minPath_entail_wit_16_1 : minPath_entail_wit_16_1.
Axiom proof_of_minPath_entail_wit_16_2 : minPath_entail_wit_16_2.
Axiom proof_of_minPath_entail_wit_16_3 : minPath_entail_wit_16_3.
Axiom proof_of_minPath_entail_wit_17 : minPath_entail_wit_17.
Axiom proof_of_minPath_entail_wit_18_1 : minPath_entail_wit_18_1.
Axiom proof_of_minPath_entail_wit_18_2 : minPath_entail_wit_18_2.
Axiom proof_of_minPath_entail_wit_19 : minPath_entail_wit_19.
Axiom proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Axiom proof_of_minPath_partial_solve_wit_1 : minPath_partial_solve_wit_1.
Axiom proof_of_minPath_partial_solve_wit_2_pure : minPath_partial_solve_wit_2_pure.
Axiom proof_of_minPath_partial_solve_wit_2 : minPath_partial_solve_wit_2.
Axiom proof_of_minPath_partial_solve_wit_3 : minPath_partial_solve_wit_3.
Axiom proof_of_minPath_partial_solve_wit_4 : minPath_partial_solve_wit_4.
Axiom proof_of_minPath_partial_solve_wit_5 : minPath_partial_solve_wit_5.
Axiom proof_of_minPath_partial_solve_wit_6 : minPath_partial_solve_wit_6.
Axiom proof_of_minPath_partial_solve_wit_7 : minPath_partial_solve_wit_7.
Axiom proof_of_minPath_partial_solve_wit_8 : minPath_partial_solve_wit_8.
Axiom proof_of_minPath_partial_solve_wit_9 : minPath_partial_solve_wit_9.
Axiom proof_of_minPath_partial_solve_wit_10 : minPath_partial_solve_wit_10.
Axiom proof_of_minPath_partial_solve_wit_11 : minPath_partial_solve_wit_11.
Axiom proof_of_minPath_partial_solve_wit_12 : minPath_partial_solve_wit_12.
Axiom proof_of_minPath_partial_solve_wit_13 : minPath_partial_solve_wit_13.

End VC_Correct.
