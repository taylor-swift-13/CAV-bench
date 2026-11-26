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
forall (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (n: Z) (x: Z) (y: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_scan_state_129 rows n i 0 x y )) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j < n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_8 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_9 := 
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (find_one_state_129 rows n n 0 x y )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
) \/
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (find_one_state_129 rows n n 0 x y )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
).

Definition minPath_safety_wit_9_split_goal_1 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (find_one_state_129 rows n n 0 x y )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ”
.

Definition minPath_safety_wit_9_split_goal_2 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (find_one_state_129 rows n n 0 x y )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((INT_MIN) <= (n * n )) ”
.

Definition minPath_safety_wit_10 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (find_one_state_129 rows n n 0 x y )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |-> (n * n ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_11 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x1" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
  **  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_12 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x1" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
  **  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_13 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (find_one_state_129 rows n n 0 x y )) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH9 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |-> (n * n ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_14 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_15 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_16 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_17 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_18 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (find_one_state_129 rows n n 0 x y )) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH9 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |-> (n * n ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_19 := 
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (find_one_state_129 rows n n 0 x y )) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (problem_129_pre_z rows k )) ,
  ((( &( "min" ) )) # Int  |-> (n * n ))
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ False ”
.

Definition minPath_safety_wit_20 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x2" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_21 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "x2" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_22 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_23 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_24 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_25 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_26 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "y1" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_27 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "y1" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_28 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_29 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_30 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_31 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_32 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_33 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_34 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_35 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_36 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_37 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_38 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_39 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_40 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ False ”
.

Definition minPath_safety_wit_41 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ False ”
.

Definition minPath_safety_wit_42 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ False ”
.

Definition minPath_safety_wit_43 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ False ”
.

Definition minPath_safety_wit_44 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "y2" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_45 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "y2" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_46 := 
forall (rows: (@list (@list Z))) (min: Z) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (min_neighbor_state_129 rows n x y min )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH7 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_47 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (0 <= t)) (PreH3 : (t <= k)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (output_prefix_129 k min t output_l )) (PreH13 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_48 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (0 <= t)) (PreH3 : (t <= k)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (output_prefix_129 k min t output_l )) (PreH13 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_49 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : (t < k)) (PreH2 : (0 <= t)) (PreH3 : (t <= k)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (output_prefix_129 k min t output_l )) (PreH13 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_50 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_51 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  (IntArray.full data k (replace_Znth (t) (1) (output_l)) )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_52 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  (IntArray.full data k (replace_Znth (t) (min) (output_l)) )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_entail_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  emp
).

Definition minPath_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
.

Definition minPath_entail_wit_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_2 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n i 0 x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.full row_ptr_2 n (Znth (i) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (IntArray.full row_ptr_2 n (Znth (i) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_3 := 
(
forall (rows: (@list (@list Z))) (row_ptr_2: Z) (i: Z) (n: Z) (x: Z) (y: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_scan_state_129 rows n i 0 x y )) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 n (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n i 0 x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (i: Z) (n: Z) (x: Z) (y: Z) (k: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_scan_state_129 rows n i 0 x y )) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  emp
).

Definition minPath_entail_wit_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (i: Z) (n: Z) (x: Z) (y: Z) (k: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH12 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_scan_state_129 rows n i 0 x y )) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_4_1 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr_2 n (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ”
  &&  emp
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ”
.

Definition minPath_entail_wit_4_2 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr_2 n (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ”
  &&  emp
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_scan_state_129 rows n i j x y )) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ”
.

Definition minPath_entail_wit_5 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_5_split_goal_1 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ”
.

Definition minPath_entail_wit_5_split_goal_2 := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_5_split_goal_spatial := 
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_6 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntPtrArray2.full grid n rows )
|--
  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ”
  &&  emp
).

Definition minPath_entail_wit_6_split_goal_1 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_6_split_goal_2 := 
forall (rows: (@list (@list Z))) (k: Z) (y: Z) (x: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (0 <= x)) (PreH5 : (x < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_scan_state_129 rows n i 0 x y )) ,
  TT && emp 
|--
  “ (find_one_state_129 rows n n 0 x y ) ”
.

Definition minPath_entail_wit_7 := 
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (find_one_state_129 rows n n 0 x y )) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH9 : (problem_129_pre_z rows k )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (row_up: Z) ,
  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (n * n )) ” 
  &&  “ ((n * n ) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
  **  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (find_one_state_129 rows n n 0 x y )) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((n * n ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH9 : (problem_129_pre_z rows k )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (row_up: Z) ,
  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (n * n )) ” 
  &&  “ ((n * n ) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
  **  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_8_1 := 
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (find_one_state_129 rows n n 0 x y )) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (problem_129_pre_z rows k )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (n * n )) ” 
  &&  “ ((n * n ) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (find_one_state_129 rows n n 0 x y )) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (problem_129_pre_z rows k )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (n * n )) ” 
  &&  “ ((n * n ) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_8_2 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_8_3 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x - 1 ))) (PreH4 : ((x - 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_down: Z) ,
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_1 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_2 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x - 1 ))) (PreH5 : ((x - 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_3 := 
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_4 := 
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n)) (PreH5 : (0 <= y)) (PreH6 : (y < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_left: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_1 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_2 := 
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= (x - 1 ))) (PreH6 : ((x - 1 ) < n)) (PreH7 : (0 <= y)) (PreH8 : (y < n)) (PreH9 : (1 <= min)) (PreH10 : (min <= (n * n ))) (PreH11 : (2 <= n)) (PreH12 : (n <= 100)) (PreH13 : ((n * n ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH17 : (problem_129_pre_z rows k )) (PreH18 : (find_one_state_129 rows n n 0 x y )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_3 := 
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_4 := 
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n)) (PreH6 : (0 <= y)) (PreH7 : (y < n)) (PreH8 : (1 <= min)) (PreH9 : (min <= (n * n ))) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_state_129 rows n n 0 x y )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_5 := 
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  emp
).

Definition minPath_entail_wit_10_5_split_goal_1 := 
forall (rows: (@list (@list Z))) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_10_6 := 
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  EX (row_right: Z) ,
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (1 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ”
  &&  emp
).

Definition minPath_entail_wit_10_6_split_goal_1 := 
forall (rows: (@list (@list Z))) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_10_6_split_goal_2 := 
forall (rows: (@list (@list Z))) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  TT && emp 
|--
  “ (1 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ”
.

Definition minPath_entail_wit_11_1 := 
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_11_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_11_1_split_goal_2 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_11_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_11_2 := 
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (min_neighbor_state_129 rows n x y (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_11_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_11_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_11_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= x)) (PreH4 : (x < n)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < n)) (PreH7 : (1 <= min)) (PreH8 : (min <= (n * n ))) (PreH9 : (2 <= n)) (PreH10 : (n <= 100)) (PreH11 : ((n * n ) < INT_MAX)) (PreH12 : ((Zlength (rows)) = n)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH15 : (problem_129_pre_z rows k )) (PreH16 : (find_one_state_129 rows n n 0 x y )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_11_3 := 
(
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_11_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_11_3_split_goal_2 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_11_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_11_4 := 
(
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ”
  &&  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_11_4_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_11_4_split_goal_2 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_11_4_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_12 := 
(
forall (rows: (@list (@list Z))) (min: Z) (y: Z) (x: Z) (n: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (min_neighbor_state_129 rows n x y min )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH7 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  (IntPtrArray2.full grid n rows )
|--
  EX (data: Z)  (out: Z)  (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min 0 output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
) \/
(
forall (rows: (@list (@list Z))) (min: Z) (y: Z) (x: Z) (n: Z) (k: Z)  __default__List_Z (PreH1 : (min_neighbor_state_129 rows n x y min )) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : ((n * n ) < INT_MAX)) (PreH5 : ((Zlength (rows)) = n)) (PreH6 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH7 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH8 : (problem_129_pre_z rows k )) ,
  TT && emp 
|--
  EX (data: Z)  (out: Z)  (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min 0 output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.full data k output_l )
).

Definition minPath_entail_wit_13_1 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  (IntArray.full data k (replace_Znth (t) (1) (output_l_2)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
) \/
(
forall (rows: (@list (@list Z))) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (replace_Znth (t) (1) (output_l_2)) ) ”
  &&  emp
).

Definition minPath_entail_wit_13_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (replace_Znth (t) (1) (output_l_2)) ) ”
.

Definition minPath_entail_wit_13_2 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  (IntArray.full data k (replace_Znth (t) (min) (output_l_2)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
) \/
(
forall (rows: (@list (@list Z))) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (replace_Znth (t) (min) (output_l_2)) ) ”
  &&  emp
).

Definition minPath_entail_wit_13_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l_2 )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (replace_Znth (t) (min) (output_l_2)) ) ”
.

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (grid: Z) (data_2: Z) (out: Z) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k)) (PreH2 : (0 <= t)) (PreH3 : (t <= k)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (output_prefix_129 k min t output_l_2 )) (PreH13 : (min_neighbor_state_129 rows n x y min )) ,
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
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (grid: Z) (data_2: Z) (out: Z) (x: Z) (y: Z) (output_l_2: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k)) (PreH2 : (0 <= t)) (PreH3 : (t <= k)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (output_prefix_129 k min t output_l_2 )) (PreH13 : (min_neighbor_state_129 rows n x y min )) ,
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
forall (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (k: Z) (y: Z) (x: Z) (j: Z) (n: Z) (i: Z)  __default__List_Z (PreH1 : (j < n)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (0 <= x)) (PreH7 : (x < n)) (PreH8 : (0 <= y)) (PreH9 : (y < n)) (PreH10 : (2 <= n)) (PreH11 : (n <= 100)) (PreH12 : ((n * n ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH16 : (problem_129_pre_z rows k )) (PreH17 : (find_one_scan_state_129 rows n i j x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr n (Znth (i) (rows) ((@nil Z))) )
|--
  “ (j < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_scan_state_129 rows n i j x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 n (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_4 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x - 1 ))) (PreH2 : ((x - 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
  **  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_up + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_up y 0 n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
.

Definition minPath_partial_solve_wit_5 := 
forall (rows: (@list (@list Z))) (row_up: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x - 1 ))) (PreH3 : ((x - 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_up n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
|--
  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_up + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_up y 0 n (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_up rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_up)
.

Definition minPath_partial_solve_wit_6 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= (x + 1 ))) (PreH2 : ((x + 1 ) < n)) (PreH3 : (0 <= y)) (PreH4 : (y < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
  **  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_down + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_down y 0 n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
.

Definition minPath_partial_solve_wit_7 := 
forall (rows: (@list (@list Z))) (row_down: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= (x + 1 ))) (PreH3 : ((x + 1 ) < n)) (PreH4 : (0 <= y)) (PreH5 : (y < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_down n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
|--
  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((row_down + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_down y 0 n (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_down rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_down)
.

Definition minPath_partial_solve_wit_8 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y - 1 ))) (PreH4 : ((y - 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
  **  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_left + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_left (y - 1 ) 0 n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
.

Definition minPath_partial_solve_wit_9 := 
forall (rows: (@list (@list Z))) (row_left: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y - 1 ))) (PreH5 : ((y - 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_left n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_left + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_left (y - 1 ) 0 n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_left rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_left)
.

Definition minPath_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= (y + 1 ))) (PreH4 : ((y + 1 ) < n)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (problem_129_pre_z rows k )) (PreH14 : (find_one_state_129 rows n n 0 x y )) (PreH15 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
  **  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_right + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_right (y + 1 ) 0 n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
.

Definition minPath_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (row_right: Z) (x: Z) (n: Z) (y: Z) (min: Z) (k: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= (y + 1 ))) (PreH5 : ((y + 1 ) < n)) (PreH6 : (1 <= min)) (PreH7 : (min <= (n * n ))) (PreH8 : (2 <= n)) (PreH9 : (n <= 100)) (PreH10 : ((n * n ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH14 : (problem_129_pre_z rows k )) (PreH15 : (find_one_state_129 rows n n 0 x y )) (PreH16 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_right n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
|--
  “ ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (problem_129_pre_z rows k ) ” 
  &&  “ (find_one_state_129 rows n n 0 x y ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((row_right + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_right (y + 1 ) 0 n (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_right rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_right)
.

Definition minPath_partial_solve_wit_12 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ ((t % ( 2 ) ) = 0) ” 
  &&  “ (t < k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min t output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data t 0 k output_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_partial_solve_wit_13 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (out: Z) (x: Z) (y: Z) (output_l: (@list Z)) (n: Z) (min: Z) (k: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (0 <= t)) (PreH4 : (t <= k)) (PreH5 : (1 <= min)) (PreH6 : (min <= (n * n ))) (PreH7 : (2 <= n)) (PreH8 : (n <= 100)) (PreH9 : ((n * n ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH12 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH13 : (output_prefix_129 k min t output_l )) (PreH14 : (min_neighbor_state_129 rows n x y min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k output_l )
|--
  “ ((t % ( 2 ) ) <> 0) ” 
  &&  “ (t < k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (output_prefix_129 k min t output_l ) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data t 0 k output_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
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
Axiom proof_of_minPath_safety_wit_39 : minPath_safety_wit_39.
Axiom proof_of_minPath_safety_wit_40 : minPath_safety_wit_40.
Axiom proof_of_minPath_safety_wit_41 : minPath_safety_wit_41.
Axiom proof_of_minPath_safety_wit_42 : minPath_safety_wit_42.
Axiom proof_of_minPath_safety_wit_43 : minPath_safety_wit_43.
Axiom proof_of_minPath_safety_wit_44 : minPath_safety_wit_44.
Axiom proof_of_minPath_safety_wit_45 : minPath_safety_wit_45.
Axiom proof_of_minPath_safety_wit_46 : minPath_safety_wit_46.
Axiom proof_of_minPath_safety_wit_47 : minPath_safety_wit_47.
Axiom proof_of_minPath_safety_wit_48 : minPath_safety_wit_48.
Axiom proof_of_minPath_safety_wit_49 : minPath_safety_wit_49.
Axiom proof_of_minPath_safety_wit_50 : minPath_safety_wit_50.
Axiom proof_of_minPath_safety_wit_51 : minPath_safety_wit_51.
Axiom proof_of_minPath_safety_wit_52 : minPath_safety_wit_52.
Axiom proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Axiom proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Axiom proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Axiom proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Axiom proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Axiom proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Axiom proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Axiom proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Axiom proof_of_minPath_entail_wit_8_1 : minPath_entail_wit_8_1.
Axiom proof_of_minPath_entail_wit_8_2 : minPath_entail_wit_8_2.
Axiom proof_of_minPath_entail_wit_8_3 : minPath_entail_wit_8_3.
Axiom proof_of_minPath_entail_wit_9_1 : minPath_entail_wit_9_1.
Axiom proof_of_minPath_entail_wit_9_2 : minPath_entail_wit_9_2.
Axiom proof_of_minPath_entail_wit_9_3 : minPath_entail_wit_9_3.
Axiom proof_of_minPath_entail_wit_9_4 : minPath_entail_wit_9_4.
Axiom proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Axiom proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Axiom proof_of_minPath_entail_wit_10_3 : minPath_entail_wit_10_3.
Axiom proof_of_minPath_entail_wit_10_4 : minPath_entail_wit_10_4.
Axiom proof_of_minPath_entail_wit_10_5 : minPath_entail_wit_10_5.
Axiom proof_of_minPath_entail_wit_10_6 : minPath_entail_wit_10_6.
Axiom proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Axiom proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Axiom proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Axiom proof_of_minPath_entail_wit_11_4 : minPath_entail_wit_11_4.
Axiom proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Axiom proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Axiom proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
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
