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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
).

Definition get_row_safety_wit_6_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
.

Definition get_row_safety_wit_6_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
.

Definition get_row_safety_wit_7 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
).

Definition get_row_safety_wit_7_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
.

Definition get_row_safety_wit_7_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
  “ ((INT_MIN) <= (total * 2 )) ”
.

Definition get_row_safety_wit_8 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (((Znth i sizes 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i sizes 0) - 1 )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (((Znth i sizes 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i sizes 0) - 1 )) ”
).

Definition get_row_safety_wit_13_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (((Znth i sizes 0) - 1 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_13_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((INT_MIN) <= ((Znth i sizes 0) - 1 )) ”
.

Definition get_row_safety_wit_14 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_15 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (out <> 0)) (PreH4 : ((-1) <= j)) (PreH5 : (j <= ((Znth i sizes 0) - 1 ))) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH10 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH11 : (0 <= total)) (PreH12 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH14 : (scan_state_87 matrix x_pre i j L )) (PreH15 : (out_len = (2 * output_size ))) (PreH16 : (out_len = (Zlength (L)))) (PreH17 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH18 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_16 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (L) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition get_row_safety_wit_17 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (L) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_18 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
.

Definition get_row_safety_wit_19 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_20 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition get_row_safety_wit_21 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_22 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_23 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_24 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_25 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_26 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_entail_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
  &&  emp
).

Definition get_row_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
.

Definition get_row_entail_wit_2 := 
(
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ”
  &&  emp
).

Definition get_row_entail_wit_2_split_goal_1 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
.

Definition get_row_entail_wit_2_split_goal_2 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (0 <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_entail_wit_3 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (L: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 L ) ” 
  &&  “ (0 = (2 * 0 )) ” 
  &&  “ (0 = (Zlength (L))) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (0))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg retval_2 0 0 L )
  **  (IntArray.undef_seg retval_2 0 ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (0 <= (total_cells_prefix_87 (matrix) (0))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 (@nil Z) ) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
  &&  emp
).

Definition get_row_entail_wit_3_split_goal_1 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (0 <= (total_cells_prefix_87 (matrix) (0))) ”
.

Definition get_row_entail_wit_3_split_goal_2 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (0 = (Zlength ((@nil Z)))) ”
.

Definition get_row_entail_wit_3_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (prefix_state_87 matrix x_pre 0 (@nil Z) ) ”
.

Definition get_row_entail_wit_3_split_goal_4 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_entail_wit_3_split_goal_5 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= rows_pre)) (PreH6 : ((Zlength (matrix)) = rows_pre)) (PreH7 : ((Zlength (sizes)) = rows_pre)) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH10 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (0 <= total)) (PreH13 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  TT && emp 
|--
  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
.

Definition get_row_entail_wit_4 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (L: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ (((Znth i sizes 0) - 1 ) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - ((Znth i sizes 0) - 1 ) )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) L_2 ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ ((-1) <= ((Znth i sizes 0) - 1 )) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
).

Definition get_row_entail_wit_4_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
.

Definition get_row_entail_wit_4_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ (scan_state_87 matrix x_pre i ((Znth i sizes 0) - 1 ) L_2 ) ”
.

Definition get_row_entail_wit_4_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ”
.

Definition get_row_entail_wit_4_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((-1) <= ((Znth i sizes 0) - 1 )) ”
.

Definition get_row_entail_wit_4_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L_2 )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L_2)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
.

Definition get_row_entail_wit_5_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr_2: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L_2 )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L_2)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (row_ptr: Z)  (L: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) L ) ” 
  &&  “ ((out_len + 2 ) = (2 * (output_size + 1 ) )) ” 
  &&  “ ((out_len + 2 ) = (Zlength (L))) ” 
  &&  “ ((output_size + 1 ) <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - (j - 1 ) )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 (out_len + 2 ) L )
  **  (IntArray.undef_seg data (out_len + 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L_2 )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L_2)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (L_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
|--
  EX (L: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) L ) ” 
  &&  “ ((out_len + 2 ) = (2 * (output_size + 1 ) )) ” 
  &&  “ ((out_len + 2 ) = (Zlength (L))) ” 
  &&  “ ((output_size + 1 ) <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - (j - 1 ) )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (IntArray.seg data 0 (out_len + 2 ) L )
).

Definition get_row_entail_wit_5_2 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr_2: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L_2 )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L_2)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (L: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - (j - 1 ) )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L_2 )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L_2)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x_pre i (j - 1 ) L_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_5_2_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L_2 )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L_2)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x_pre i (j - 1 ) L_2 ) ”
.

Definition get_row_entail_wit_6 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L_2 )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L_2)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (L: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L_2 )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L_2)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (output_size <= (total_cells_prefix_87 (matrix) ((i + 1 )))) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) L_2 ) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
).

Definition get_row_entail_wit_6_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L_2 )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L_2)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (output_size <= (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
.

Definition get_row_entail_wit_6_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L_2 )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L_2)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (prefix_state_87 matrix x_pre (i + 1 ) L_2 ) ”
.

Definition get_row_entail_wit_6_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_size: Z) (out_len: Z) (L_2: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L_2 )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L_2)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
|--
  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_return_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data_2: Z) (output_size_2: Z) (out_len: Z) (L: (@list Z)) (total_2: Z) (out: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total_2)) (PreH10 : (((total_2 * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size_2 ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size_2 <= (total_cells_prefix_87 (matrix) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data_2 0 out_len L )
  **  (IntArray.undef_seg data_2 out_len ((total_2 * 2 ) + 2 ) )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z)  (total: Z) ,
  “ (out <> 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (total + 1 )) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 (output_size * 2 ) output_l )
  **  (IntArray.undef_seg data (output_size * 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data_2: Z) (output_size_2: Z) (out_len: Z) (L: (@list Z)) (total_2: Z) (out: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total_2)) (PreH10 : (((total_2 * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size_2 ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size_2 <= (total_cells_prefix_87 (matrix) (i)))) ,
  (IntArray.seg data_2 0 out_len L )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ ((output_size_2 * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= ((total_cells_prefix_87 (matrix) (rows_pre)) + 1 )) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  (IntArray.seg data_2 0 (output_size_2 * 2 ) output_l )
).

Definition get_row_partial_solve_wit_1 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_partial_solve_wit_2 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : ((Zlength (matrix)) = rows_pre)) (PreH5 : ((Zlength (sizes)) = rows_pre)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : (0 <= total)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i >= rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3_pure := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (rows_pre <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (total >= INT_MIN)) (PreH6 : (x_pre >= INT_MIN)) (PreH7 : (rows_pre >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval <> 0)) (PreH10 : (i >= rows_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= rows_pre)) (PreH13 : ((Zlength (matrix)) = rows_pre)) (PreH14 : ((Zlength (sizes)) = rows_pre)) (PreH15 : (row_sizes_match_87 matrix sizes )) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH19 : (0 <= total)) (PreH20 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
).

Definition get_row_partial_solve_wit_3_pure_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (rows_pre <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (total >= INT_MIN)) (PreH6 : (x_pre >= INT_MIN)) (PreH7 : (rows_pre >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval <> 0)) (PreH10 : (i >= rows_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= rows_pre)) (PreH13 : ((Zlength (matrix)) = rows_pre)) (PreH14 : ((Zlength (sizes)) = rows_pre)) (PreH15 : (row_sizes_match_87 matrix sizes )) (PreH16 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH17 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH19 : (0 <= total)) (PreH20 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_partial_solve_wit_3_aux := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= rows_pre)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (i)))) ,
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
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3 := get_row_partial_solve_wit_3_pure -> get_row_partial_solve_wit_3_aux.

Definition get_row_partial_solve_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((Zlength (matrix)) = rows_pre)) (PreH6 : ((Zlength (sizes)) = rows_pre)) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH9 : (0 <= total)) (PreH10 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : (prefix_state_87 matrix x_pre i L )) (PreH13 : (out_len = (2 * output_size ))) (PreH14 : (out_len = (Zlength (L)))) (PreH15 : (output_size <= (total_cells_prefix_87 (matrix) (i)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (prefix_state_87 matrix x_pre i L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= (total_cells_prefix_87 (matrix) (i))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : (j >= 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (out <> 0)) (PreH5 : ((-1) <= j)) (PreH6 : (j <= ((Znth i sizes 0) - 1 ))) (PreH7 : ((Zlength (matrix)) = rows_pre)) (PreH8 : ((Zlength (sizes)) = rows_pre)) (PreH9 : (row_sizes_match_87 matrix sizes )) (PreH10 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH11 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH12 : (0 <= total)) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : (scan_state_87 matrix x_pre i j L )) (PreH16 : (out_len = (2 * output_size ))) (PreH17 : (out_len = (Zlength (L)))) (PreH18 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH19 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i j L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (matrix) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i j L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (((data + (out_len * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 out_len L )
.

Definition get_row_partial_solve_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_ptr: Z) (output_size: Z) (out_len: Z) (L: (@list Z)) (total: Z) (j: Z) (out: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (out <> 0)) (PreH6 : ((-1) <= j)) (PreH7 : (j <= ((Znth i sizes 0) - 1 ))) (PreH8 : ((Zlength (matrix)) = rows_pre)) (PreH9 : ((Zlength (sizes)) = rows_pre)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (0 <= total)) (PreH14 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : (scan_state_87 matrix x_pre i j L )) (PreH17 : (out_len = (2 * output_size ))) (PreH18 : (out_len = (Zlength (L)))) (PreH19 : (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j ))) (PreH20 : (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (L) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ (scan_state_87 matrix x_pre i j L ) ” 
  &&  “ (out_len = (2 * output_size )) ” 
  &&  “ (out_len = (Zlength (L))) ” 
  &&  “ (output_size <= ((((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) - 1 ) - j )) ” 
  &&  “ (((total_cells_prefix_87 (matrix) (i)) + (Znth i sizes 0) ) <= total) ”
  &&  (((data + ((out_len + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.seg data 0 (out_len + 1 ) (app (L) ((cons (i) ((@nil Z))))) )
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (matrix) ((@nil Z))))) (Znth (i) (matrix) ((@nil Z))) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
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
Axiom proof_of_get_row_safety_wit_25 : get_row_safety_wit_25.
Axiom proof_of_get_row_safety_wit_26 : get_row_safety_wit_26.
Axiom proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Axiom proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Axiom proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Axiom proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Axiom proof_of_get_row_entail_wit_5_1 : get_row_entail_wit_5_1.
Axiom proof_of_get_row_entail_wit_5_2 : get_row_entail_wit_5_2.
Axiom proof_of_get_row_entail_wit_6 : get_row_entail_wit_6.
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
