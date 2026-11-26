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
Require Import p087_get_row.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

(*----- Function get_row -----*)

Definition get_row_safety_wit_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_3 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
).

Definition get_row_safety_wit_3_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ”
.

Definition get_row_safety_wit_3_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_safety_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> (total + (Znth i sizes 0) ))
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_safety_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
.

Definition get_row_safety_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((total * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total * 2 )) ”
.

Definition get_row_safety_wit_8 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_9 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_10 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_11 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_12 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_13 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH24 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (((Znth i sizes 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i sizes 0) - 1 )) ”
.

Definition get_row_safety_wit_14 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH24 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_15 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= j)) (PreH4 : (j < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i j output_l )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH26 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_16 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition get_row_safety_wit_17 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_18 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
.

Definition get_row_safety_wit_19 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_20 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition get_row_safety_wit_21 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_22 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= (j - 1 ))) (PreH4 : ((j - 1 ) < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i (j - 1 ) output_l )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH26 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_23 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (i: Z) (j: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= (j - 1 ))) (PreH4 : ((j - 1 ) < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i (j - 1 ) output_l )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH26 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_24 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre (i + 1 ) output_l )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH12 : (0 <= rows_pre)) (PreH13 : (rows_pre <= 100)) (PreH14 : ((Zlength (matrix)) = rows_pre)) (PreH15 : ((Zlength (sizes)) = rows_pre)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x_pre )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_entail_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 = (total_cells_prefix_87 (matrix) (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= (100 * 0 )) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
  &&  emp
).

Definition get_row_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_1_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
.

Definition get_row_entail_wit_2 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((total + (Znth i sizes 0) ) <= (100 * (i + 1 ) )) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) <= (100 * (i + 1 ) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
  &&  emp
).

Definition get_row_entail_wit_2_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) <= (100 * (i + 1 ) )) ”
.

Definition get_row_entail_wit_2_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) <= (total_cells_prefix_87 (matrix) (rows_pre))) ”
.

Definition get_row_entail_wit_2_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_entail_wit_2_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
.

Definition get_row_entail_wit_3 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((0 * 2 ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 output_l ) ” 
  &&  “ ((0 * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ ((0 * 2 ) = (Zlength ((@nil Z)))) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 (@nil Z) ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
  &&  emp
).

Definition get_row_entail_wit_3_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_3_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((0 * 2 ) = (Zlength ((@nil Z)))) ”
.

Definition get_row_entail_wit_3_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (prefix_state_87 matrix x_pre 0 (@nil Z) ) ”
.

Definition get_row_entail_wit_3_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : (0 <= rows_pre)) (PreH7 : (rows_pre <= 100)) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x_pre )) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH13 : (0 <= total)) (PreH14 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : (total <= (100 * i ))) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
.

Definition get_row_entail_wit_4 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (prefix_state_87 matrix x_pre i output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
).

Definition get_row_entail_wit_4_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_4_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Znth i sizes 0) <= 100) ”
.

Definition get_row_entail_wit_4_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ (0 <= (Znth i sizes 0)) ”
.

Definition get_row_entail_wit_4_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ”
.

Definition get_row_entail_wit_4_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
.

Definition get_row_entail_wit_5 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (row_ptr_2: Z) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH24 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ (((Znth i sizes 0) - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH24 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) output_l_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_5_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH24 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_5_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH24 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_6_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr_2: Z) (data: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_6_1_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_6_1_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_6_2 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr_2: Z) (data: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (row_ptr: Z)  (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (out_len + 2 )) ” 
  &&  “ (0 <= (out_len + 2 )) ” 
  &&  “ (((out_len + 2 ) + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 (out_len + 2 ) output_l )
  **  (IntArray.undef_seg data (out_len + 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH28 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (out_len + 2 )) ” 
  &&  “ (0 <= (out_len + 2 )) ” 
  &&  “ (((out_len + 2 ) + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntArray.seg data 0 (out_len + 2 ) output_l )
).

Definition get_row_entail_wit_7 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (row_ptr_2: Z) (i: Z) (j: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= (j - 1 ))) (PreH4 : ((j - 1 ) < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH26 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (j: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= (j - 1 ))) (PreH4 : ((j - 1 ) < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH26 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  emp
).

Definition get_row_entail_wit_7_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (j: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : ((-1) <= (j - 1 ))) (PreH4 : ((j - 1 ) < (Znth i sizes 0))) (PreH5 : (out <> 0)) (PreH6 : ((output_size * 2 ) = out_len)) (PreH7 : (0 <= out_len)) (PreH8 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 )) (PreH13 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH14 : (0 <= rows_pre)) (PreH15 : (rows_pre <= 100)) (PreH16 : ((Zlength (matrix)) = rows_pre)) (PreH17 : ((Zlength (sizes)) = rows_pre)) (PreH18 : (row_sizes_match_87 matrix sizes )) (PreH19 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH20 : (0 <= (Znth i sizes 0))) (PreH21 : ((Znth i sizes 0) <= 100)) (PreH22 : (problem_87_pre_z matrix x_pre )) (PreH23 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH24 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH25 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH26 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_8 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH27 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH27 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 ) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
).

Definition get_row_entail_wit_8_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH27 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_8_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH27 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_8_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH27 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_entail_wit_9 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : (0 <= rows_pre)) (PreH13 : (rows_pre <= 100)) (PreH14 : ((Zlength (matrix)) = rows_pre)) (PreH15 : ((Zlength (sizes)) = rows_pre)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x_pre )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH21 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : (0 <= rows_pre)) (PreH13 : (rows_pre <= 100)) (PreH14 : ((Zlength (matrix)) = rows_pre)) (PreH15 : ((Zlength (sizes)) = rows_pre)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x_pre )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH21 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  emp
).

Definition get_row_entail_wit_9_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l_2)))) (PreH12 : (0 <= rows_pre)) (PreH13 : (rows_pre <= 100)) (PreH14 : ((Zlength (matrix)) = rows_pre)) (PreH15 : ((Zlength (sizes)) = rows_pre)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x_pre )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH21 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_return_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data_2: Z) (output_l_2: (@list Z)) (total_2: Z) (out_len: Z) (output_size_2: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size_2 * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total_2 * 2 ) + 2 ))) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 <= total_2)) (PreH10 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size_2 * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH22 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data_2 0 out_len output_l_2 )
  **  (IntArray.undef_seg data_2 out_len ((total_2 * 2 ) + 2 ) )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z)  (total: Z) ,
  “ (out <> 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 (output_size * 2 ) output_l )
  **  (IntArray.undef_seg data (output_size * 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data_2: Z) (output_l_2: (@list Z)) (total_2: Z) (out_len: Z) (output_size_2: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((output_size_2 * 2 ) = out_len)) (PreH6 : (0 <= out_len)) (PreH7 : ((out_len + 1 ) < ((total_2 * 2 ) + 2 ))) (PreH8 : (0 <= output_size_2)) (PreH9 : (output_size_2 <= total_2)) (PreH10 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH12 : ((output_size_2 * 2 ) = (Zlength (output_l_2)))) (PreH13 : (0 <= rows_pre)) (PreH14 : (rows_pre <= 100)) (PreH15 : ((Zlength (matrix)) = rows_pre)) (PreH16 : ((Zlength (sizes)) = rows_pre)) (PreH17 : (row_sizes_match_87 matrix sizes )) (PreH18 : (problem_87_pre_z matrix x_pre )) (PreH19 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH20 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH21 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH22 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data_2 0 out_len output_l_2 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ ((output_size_2 * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  (IntArray.seg data_2 0 (output_size_2 * 2 ) output_l )
).

Definition get_row_partial_solve_wit_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (total <= (100 * i )) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_partial_solve_wit_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre <= 100)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (problem_87_pre_z matrix x_pre )) (PreH10 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH11 : (0 <= total)) (PreH12 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (total <= (100 * i ))) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i >= rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (total <= (100 * i )) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3_pure := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_partial_solve_wit_3_aux := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : (0 <= rows_pre)) (PreH6 : (rows_pre <= 100)) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : (problem_87_pre_z matrix x_pre )) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= total)) (PreH13 : (total <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (total <= (100 * i ))) (PreH15 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH16 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH17 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH18 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (total <= (100 * i )) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3 := get_row_partial_solve_wit_3_pure -> get_row_partial_solve_wit_3_aux.

Definition get_row_partial_solve_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (output_size: Z) (out_len: Z) (total: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((output_size * 2 ) = out_len)) (PreH5 : (0 <= out_len)) (PreH6 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : (prefix_state_87 matrix x_pre i output_l )) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH12 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x_pre )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH24 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (prefix_state_87 matrix x_pre i output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : (j >= 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (out <> 0)) (PreH7 : ((output_size * 2 ) = out_len)) (PreH8 : (0 <= out_len)) (PreH9 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH10 : (0 <= output_size)) (PreH11 : (output_size <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (scan_state_87 matrix x_pre i j output_l )) (PreH14 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH15 : (0 <= rows_pre)) (PreH16 : (rows_pre <= 100)) (PreH17 : ((Zlength (matrix)) = rows_pre)) (PreH18 : ((Zlength (sizes)) = rows_pre)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH21 : (0 <= (Znth i sizes 0))) (PreH22 : ((Znth i sizes 0) <= 100)) (PreH23 : (problem_87_pre_z matrix x_pre )) (PreH24 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH25 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH26 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH27 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (matrix) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((data + (out_len * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len output_l )
.

Definition get_row_partial_solve_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (data: Z) (output_l: (@list Z)) (total: Z) (out_len: Z) (output_size: Z) (out: Z) (j: Z) (i: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (out <> 0)) (PreH8 : ((output_size * 2 ) = out_len)) (PreH9 : (0 <= out_len)) (PreH10 : ((out_len + 1 ) < ((total * 2 ) + 2 ))) (PreH11 : (0 <= output_size)) (PreH12 : (output_size <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH14 : (scan_state_87 matrix x_pre i j output_l )) (PreH15 : ((output_size * 2 ) = (Zlength (output_l)))) (PreH16 : (0 <= rows_pre)) (PreH17 : (rows_pre <= 100)) (PreH18 : ((Zlength (matrix)) = rows_pre)) (PreH19 : ((Zlength (sizes)) = rows_pre)) (PreH20 : (row_sizes_match_87 matrix sizes )) (PreH21 : ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0))) (PreH22 : (0 <= (Znth i sizes 0))) (PreH23 : ((Znth i sizes 0) <= 100)) (PreH24 : (problem_87_pre_z matrix x_pre )) (PreH25 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH26 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH27 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH28 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((output_size * 2 ) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ ((out_len + 1 ) < ((total * 2 ) + 2 )) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((data + ((out_len + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_get_row_safety_wit_1 : get_row_safety_wit_1.
Axiom proof_of_get_row_safety_wit_2 : get_row_safety_wit_2.
Axiom proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Axiom proof_of_get_row_safety_wit_4 : get_row_safety_wit_4.
Axiom proof_of_get_row_safety_wit_5 : get_row_safety_wit_5.
Axiom proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Axiom proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Axiom proof_of_get_row_safety_wit_8 : get_row_safety_wit_8.
Axiom proof_of_get_row_safety_wit_9 : get_row_safety_wit_9.
Axiom proof_of_get_row_safety_wit_10 : get_row_safety_wit_10.
Axiom proof_of_get_row_safety_wit_11 : get_row_safety_wit_11.
Axiom proof_of_get_row_safety_wit_12 : get_row_safety_wit_12.
Axiom proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Axiom proof_of_get_row_safety_wit_14 : get_row_safety_wit_14.
Axiom proof_of_get_row_safety_wit_15 : get_row_safety_wit_15.
Axiom proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Axiom proof_of_get_row_safety_wit_17 : get_row_safety_wit_17.
Axiom proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Axiom proof_of_get_row_safety_wit_19 : get_row_safety_wit_19.
Axiom proof_of_get_row_safety_wit_20 : get_row_safety_wit_20.
Axiom proof_of_get_row_safety_wit_21 : get_row_safety_wit_21.
Axiom proof_of_get_row_safety_wit_22 : get_row_safety_wit_22.
Axiom proof_of_get_row_safety_wit_23 : get_row_safety_wit_23.
Axiom proof_of_get_row_safety_wit_24 : get_row_safety_wit_24.
Axiom proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Axiom proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Axiom proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Axiom proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Axiom proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Axiom proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Axiom proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Axiom proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Axiom proof_of_get_row_entail_wit_8 : get_row_entail_wit_8.
Axiom proof_of_get_row_entail_wit_9 : get_row_entail_wit_9.
Axiom proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Axiom proof_of_get_row_partial_solve_wit_1 : get_row_partial_solve_wit_1.
Axiom proof_of_get_row_partial_solve_wit_2 : get_row_partial_solve_wit_2.
Axiom proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Axiom proof_of_get_row_partial_solve_wit_3 : get_row_partial_solve_wit_3.
Axiom proof_of_get_row_partial_solve_wit_4 : get_row_partial_solve_wit_4.
Axiom proof_of_get_row_partial_solve_wit_5 : get_row_partial_solve_wit_5.
Axiom proof_of_get_row_partial_solve_wit_6 : get_row_partial_solve_wit_6.
Axiom proof_of_get_row_partial_solve_wit_7 : get_row_partial_solve_wit_7.

End VC_Correct.
