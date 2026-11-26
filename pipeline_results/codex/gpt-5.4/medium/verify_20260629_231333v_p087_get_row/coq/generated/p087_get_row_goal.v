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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.

(*----- Function p087_get_row -----*)

Definition p087_get_row_safety_wit_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre < INT_MAX)) (PreH3 : ((Zlength (rows_l)) = rows_pre)) (PreH4 : ((Zlength (size_l)) = rows_pre)) (PreH5 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH6 : (0 <= (sum (size_l)))) (PreH7 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p087_get_row_safety_wit_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre < INT_MAX)) (PreH3 : ((Zlength (rows_l)) = rows_pre)) (PreH4 : ((Zlength (size_l)) = rows_pre)) (PreH5 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH6 : (0 <= (sum (size_l)))) (PreH7 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  ((( &( "total_cells" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "res" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p087_get_row_safety_wit_3 := 
forall (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p087_get_row_safety_wit_4 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ ((total_cells + (Znth i size_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total_cells + (Znth i size_l 0) )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ ((total_cells + (Znth i size_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total_cells + (Znth i size_l 0) )) ”
).

Definition p087_get_row_safety_wit_4_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ ((total_cells + (Znth i size_l 0) ) <= INT_MAX) ”
.

Definition p087_get_row_safety_wit_4_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ ((INT_MIN) <= (total_cells + (Znth i size_l 0) )) ”
.

Definition p087_get_row_safety_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_cells" ) )) # Int  |-> (total_cells + (Znth i size_l 0) ))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p087_get_row_safety_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  ((( &( "out_data" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ ((total_cells * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total_cells * 2 )) ”
.

Definition p087_get_row_safety_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  ((( &( "out_data" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p087_get_row_safety_wit_8 := 
forall (out_data: Z) (total_cells: Z) (PreH1 : (out_data <> 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntArray.undef_full out_data (total_cells * 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p087_get_row_safety_wit_9 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "row_size" ) )) # Int  |-> (Znth i size_l 0))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (((Znth i size_l 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i size_l 0) - 1 )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "row_size" ) )) # Int  |-> (Znth i size_l 0))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (((Znth i size_l 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i size_l 0) - 1 )) ”
).

Definition p087_get_row_safety_wit_9_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "row_size" ) )) # Int  |-> (Znth i size_l 0))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (((Znth i size_l 0) - 1 ) <= INT_MAX) ”
.

Definition p087_get_row_safety_wit_9_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "row_size" ) )) # Int  |-> (Znth i size_l 0))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ ((INT_MIN) <= ((Znth i size_l 0) - 1 )) ”
.

Definition p087_get_row_safety_wit_10 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "row_size" ) )) # Int  |-> (Znth i size_l 0))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p087_get_row_safety_wit_11 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size <= total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = (2 * out_size ))) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH18 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH19 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) (PreH20 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2)))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p087_get_row_safety_wit_12 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l)) = (2 * out_size ))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ ((out_size * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size * 2 )) ”
.

Definition p087_get_row_safety_wit_13 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l)) = (2 * out_size ))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p087_get_row_safety_wit_14 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  “ (((out_size * 2 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((out_size * 2 ) + 1 )) ”
.

Definition p087_get_row_safety_wit_15 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  “ ((out_size * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size * 2 )) ”
.

Definition p087_get_row_safety_wit_16 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p087_get_row_safety_wit_17 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p087_get_row_safety_wit_18 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  (IntArray.seg out_data 0 (((2 * out_size ) + 1 ) + 1 ) (app (out_l) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p087_get_row_safety_wit_19 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  (IntArray.seg out_data 0 (((2 * out_size ) + 1 ) + 1 ) (app (out_l) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p087_get_row_safety_wit_20 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  (IntArray.seg out_data 0 (((2 * out_size ) + 1 ) + 1 ) (app (out_l) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p087_get_row_safety_wit_21 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH21 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2)))) ,
  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_size" ) )) # Int  |-> row_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition p087_get_row_safety_wit_22 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l)) = (2 * out_size ))) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH20 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) (PreH21 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2)))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> out_data)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p087_get_row_entail_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  ((&((retval)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((retval)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  ((( &( "total_cells" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((retval)  # "RowResult" ->ₛ "len")) # Int  |->_)
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (rows_pre <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (rows_pre >= INT_MIN)) (PreH5 : (x_pre >= INT_MIN)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (retval <> 0)) (PreH8 : (0 <= rows_pre)) (PreH9 : (rows_pre < INT_MAX)) (PreH10 : ((Zlength (rows_l)) = rows_pre)) (PreH11 : ((Zlength (size_l)) = rows_pre)) (PreH12 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH13 : (0 <= (sum (size_l)))) (PreH14 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  ((( &( "total_cells" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  TT && emp 
).

Definition p087_get_row_entail_wit_1_split_goal_emp := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (rows_pre <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (rows_pre >= INT_MIN)) (PreH5 : (x_pre >= INT_MIN)) (PreH6 : (0 >= INT_MIN)) (PreH7 : (retval <> 0)) (PreH8 : (0 <= rows_pre)) (PreH9 : (rows_pre < INT_MAX)) (PreH10 : ((Zlength (rows_l)) = rows_pre)) (PreH11 : ((Zlength (size_l)) = rows_pre)) (PreH12 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH13 : (0 <= (sum (size_l)))) (PreH14 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  ((( &( "total_cells" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  TT && emp 
.

Definition p087_get_row_entail_wit_2 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z)  __default__List_Z (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  EX (total_cells: Z) ,
  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z)))))) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (total_cells = (sum ((sublist (0) (0) (size_l))))) ” 
  &&  “ (0 <= total_cells) ” 
  &&  “ (total_cells <= (sum (size_l))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z)  __default__List_Z (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ ((sum ((sublist (0) (0) (size_l)))) <= (sum (size_l))) ” 
  &&  “ (0 <= (sum ((sublist (0) (0) (size_l))))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ (((0 <= (Znth 0 size_l 0)) /\ ((Znth 0 size_l 0) = (Zlength ((Znth 0 rows_l __default__List_Z))))) /\ ((0 <= (Znth (rows_pre - 1 ) size_l 0)) /\ ((Znth (rows_pre - 1 ) size_l 0) = (Zlength ((Znth (rows_pre - 1 ) rows_l __default__List_Z)))))) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ (0 <= rows_pre) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> (sum ((sublist (0) (0) (size_l)))))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
).

Definition p087_get_row_entail_wit_2_split_goal_1 := 
forall (size_l: (@list Z)) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ ((sum ((sublist (0) (0) (size_l)))) <= (sum (size_l))) ”
.

Definition p087_get_row_entail_wit_2_split_goal_2 := 
forall (size_l: (@list Z)) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (0 <= (sum ((sublist (0) (0) (size_l))))) ”
.

Definition p087_get_row_entail_wit_2_split_goal_3 := 
forall (rows_pre: Z) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (0 <= rows_pre) ”
.

Definition p087_get_row_entail_wit_2_split_goal_4 := 
forall (size_l: (@list Z)) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ ((2 * (sum (size_l)) ) < INT_MAX) ”
.

Definition p087_get_row_entail_wit_2_split_goal_5 := 
forall (size_l: (@list Z)) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (0 <= (sum (size_l))) ”
.

Definition p087_get_row_entail_wit_2_split_goal_6 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z)  __default__List_Z (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (((0 <= (Znth 0 size_l 0)) /\ ((Znth 0 size_l 0) = (Zlength ((Znth 0 rows_l __default__List_Z))))) /\ ((0 <= (Znth (rows_pre - 1 ) size_l 0)) /\ ((Znth (rows_pre - 1 ) size_l 0) = (Zlength ((Znth (rows_pre - 1 ) rows_l __default__List_Z)))))) ”
.

Definition p087_get_row_entail_wit_2_split_goal_7 := 
forall (rows_pre: Z) (size_l: (@list Z)) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ ((Zlength (size_l)) = rows_pre) ”
.

Definition p087_get_row_entail_wit_2_split_goal_8 := 
forall (rows_pre: Z) (rows_l: (@list (@list Z))) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ ((Zlength (rows_l)) = rows_pre) ”
.

Definition p087_get_row_entail_wit_2_split_goal_9 := 
forall (rows_pre: Z) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (rows_pre < INT_MAX) ”
.

Definition p087_get_row_entail_wit_2_split_goal_10 := 
forall (rows_pre: Z) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  “ (0 <= rows_pre) ”
.

Definition p087_get_row_entail_wit_2_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (PreH1 : (res_v <> 0)) ,
  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> (sum ((sublist (0) (0) (size_l)))))
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
.

Definition p087_get_row_entail_wit_3 := 
(
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
|--
  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z)))))) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ ((total_cells + (Znth i size_l 0) ) = (sum ((sublist (0) ((i + 1 )) (size_l))))) ” 
  &&  “ (0 <= (total_cells + (Znth i size_l 0) )) ” 
  &&  “ ((total_cells + (Znth i size_l 0) ) <= (sum (size_l))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
) \/
(
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  TT && emp 
|--
  “ ((total_cells + (Znth i size_l 0) ) <= (sum (size_l))) ” 
  &&  “ (0 <= (total_cells + (Znth i size_l 0) )) ” 
  &&  “ ((total_cells + (Znth i size_l 0) ) = (sum ((sublist (0) ((i + 1 )) (size_l))))) ”
  &&  emp
).

Definition p087_get_row_entail_wit_3_split_goal_1 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  TT && emp 
|--
  “ ((total_cells + (Znth i size_l 0) ) <= (sum (size_l))) ”
.

Definition p087_get_row_entail_wit_3_split_goal_2 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  TT && emp 
|--
  “ (0 <= (total_cells + (Znth i size_l 0) )) ”
.

Definition p087_get_row_entail_wit_3_split_goal_3 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  TT && emp 
|--
  “ ((total_cells + (Znth i size_l 0) ) = (sum ((sublist (0) ((i + 1 )) (size_l))))) ”
.

Definition p087_get_row_entail_wit_4 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows_pre)) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH8 : (0 <= (sum (size_l)))) (PreH9 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= rows_pre)) (PreH12 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH13 : (0 <= total_cells)) (PreH14 : (total_cells <= (sum (size_l)))) ,
  (IntArray.undef_full retval (total_cells * 2 ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (retval <> 0) ”
  &&  (IntArray.undef_full retval (total_cells * 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (x_pre <= INT_MAX)) (PreH2 : (rows_pre <= INT_MAX)) (PreH3 : (x_pre >= INT_MIN)) (PreH4 : (rows_pre >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (i >= rows_pre)) (PreH7 : (0 <= rows_pre)) (PreH8 : (rows_pre < INT_MAX)) (PreH9 : ((Zlength (rows_l)) = rows_pre)) (PreH10 : ((Zlength (size_l)) = rows_pre)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH12 : (0 <= (sum (size_l)))) (PreH13 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH17 : (0 <= total_cells)) (PreH18 : (total_cells <= (sum (size_l)))) ,
  (IntArray.undef_full retval (total_cells * 2 ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  (IntArray.undef_full retval (total_cells * 2 ) )
).

Definition p087_get_row_entail_wit_4_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z) (retval: Z)  __default__List_Z (PreH1 : (x_pre <= INT_MAX)) (PreH2 : (rows_pre <= INT_MAX)) (PreH3 : (x_pre >= INT_MIN)) (PreH4 : (rows_pre >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (i >= rows_pre)) (PreH7 : (0 <= rows_pre)) (PreH8 : (rows_pre < INT_MAX)) (PreH9 : ((Zlength (rows_l)) = rows_pre)) (PreH10 : ((Zlength (size_l)) = rows_pre)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH12 : (0 <= (sum (size_l)))) (PreH13 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH17 : (0 <= total_cells)) (PreH18 : (total_cells <= (sum (size_l)))) ,
  (IntArray.undef_full retval (total_cells * 2 ) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  (IntArray.undef_full retval (total_cells * 2 ) )
.

Definition p087_get_row_entail_wit_5 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_data: Z) (total_cells: Z) (k_2: Z)  __default__List_Z (PreH1 : (out_data <> 0)) ,
  (IntArray.undef_full out_data (total_cells * 2 ) )
|--
  EX (res_v: Z)  (out_l: (@list Z))  (out_size: Z) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= (sum ((sublist (0) (0) (size_l))))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < 0)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < 0)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_data: Z) (total_cells: Z) (k_2: Z)  __default__List_Z (PreH1 : (out_data <> 0)) ,
  (IntArray.undef_full out_data (total_cells * 2 ) )
|--
  EX (x_2: Z)  (x: Z)  (res_v: Z)  (out_l: (@list Z))  (out_size: Z) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= (sum ((sublist (0) (0) (size_l))))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < 0)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < 0)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ”
  &&  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |-> x_2)
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((( &( "res" ) )) # Ptr  |-> res_v)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
).

Definition p087_get_row_entail_wit_6 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_data: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z) (k_2: Z) (k_3: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_sizes_pre rows_pre size_l )
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l_2 )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ ((Znth i size_l 0) = (Znth i size_l 0)) ” 
  &&  “ ((-1) <= ((Znth i size_l 0) - 1 )) ” 
  &&  “ (((Znth i size_l 0) - 1 ) < (Znth i size_l 0)) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + ((Znth i size_l 0) - (((Znth i size_l 0) - 1 ) + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (((Znth i size_l 0) - 1 ) < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ” 
  &&  “ forall (c_2: Z) , ((((((Znth i size_l 0) - 1 ) < c_2) /\ (c_2 < (Znth i size_l 0))) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2))) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i size_l 0) (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z) (k_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0))))) ” 
  &&  “ ((-1) <= ((Znth i size_l 0) - 1 )) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (IntArray.full row_ptr (Znth i size_l 0) (Znth i rows_l __default__List_Z) )
).

Definition p087_get_row_entail_wit_6_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (k_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c))) ”
.

Definition p087_get_row_entail_wit_6_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0))))) ”
.

Definition p087_get_row_entail_wit_6_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  “ ((-1) <= ((Znth i size_l 0) - 1 )) ”
.

Definition p087_get_row_entail_wit_6_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition p087_get_row_entail_wit_6_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH15 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < out_size)) -> (((((0 <= (Znth (2 * k_4 ) out_l_2 0)) /\ ((Znth (2 * k_4 ) out_l_2 0) < i)) /\ (0 <= (Znth ((2 * k_4 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_4 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_4 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_4 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_4: Z) , forall (c_3: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_3)) /\ (c_3 < (Znth r_4 size_l 0))) /\ ((Znth c_3 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 rows_l )
|--
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (IntArray.full row_ptr (Znth i size_l 0) (Znth i rows_l __default__List_Z) )
.

Definition p087_get_row_entail_wit_7 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l_2 0)) /\ (((Znth (2 * k ) out_l_2 0) < i) \/ (((Znth (2 * k ) out_l_2 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l_2 0) (Znth (Znth (2 * k ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0)))))) (PreH21 : forall (r_3: Z) , forall (c: Z) , ((((((0 <= r_3) /\ (r_3 < i)) /\ (0 <= c)) /\ (c < (Znth r_3 size_l 0))) /\ ((Znth c (Znth r_3 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_3)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) = c_2)))) ,
  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l_2 )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < total_cells) ” 
  &&  “ (0 <= (out_size * 2 )) ” 
  &&  “ (((out_size * 2 ) + 1 ) < (2 * total_cells )) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l_2 0)) /\ (((Znth (2 * k ) out_l_2 0) < i) \/ (((Znth (2 * k ) out_l_2 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l_2 0) (Znth (Znth (2 * k ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0)))))) (PreH21 : forall (r_3: Z) , forall (c: Z) , ((((((0 <= r_3) /\ (r_3 < i)) /\ (0 <= c)) /\ (c < (Znth r_3 size_l 0))) /\ ((Znth c (Znth r_3 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_3)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) = c_2)))) ,
  TT && emp 
|--
  “ (((out_size * 2 ) + 1 ) < (2 * total_cells )) ” 
  &&  “ (out_size < total_cells) ”
  &&  emp
).

Definition p087_get_row_entail_wit_7_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l_2 0)) /\ (((Znth (2 * k ) out_l_2 0) < i) \/ (((Znth (2 * k ) out_l_2 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l_2 0) (Znth (Znth (2 * k ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0)))))) (PreH21 : forall (r_3: Z) , forall (c: Z) , ((((((0 <= r_3) /\ (r_3 < i)) /\ (0 <= c)) /\ (c < (Znth r_3 size_l 0))) /\ ((Znth c (Znth r_3 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_3)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) = c_2)))) ,
  TT && emp 
|--
  “ (((out_size * 2 ) + 1 ) < (2 * total_cells )) ”
.

Definition p087_get_row_entail_wit_7_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l_2 0)) /\ (((Znth (2 * k ) out_l_2 0) < i) \/ (((Znth (2 * k ) out_l_2 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l_2 0) (Znth (Znth (2 * k ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0)))))) (PreH21 : forall (r_3: Z) , forall (c: Z) , ((((((0 <= r_3) /\ (r_3 < i)) /\ (0 <= c)) /\ (c < (Znth r_3 size_l 0))) /\ ((Znth c (Znth r_3 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_3)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) = c_2)))) ,
  TT && emp 
|--
  “ (out_size < total_cells) ”
.

Definition p087_get_row_entail_wit_8 := 
(
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) ,
  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) (app (out_l_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < total_cells) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = ((2 * out_size ) + 1 )) ” 
  &&  “ ((Znth (2 * out_size ) out_l 0) = i) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
) \/
(
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) ,
  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
|--
  “ ((Znth (2 * out_size ) (app (out_l_2) ((cons (i) ((@nil Z))))) 0) = i) ” 
  &&  “ ((Zlength ((app (out_l_2) ((cons (i) ((@nil Z))))))) = ((2 * out_size ) + 1 )) ”
  &&  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
).

Definition p087_get_row_entail_wit_8_split_goal_1 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) ,
  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
|--
  “ ((Znth (2 * out_size ) (app (out_l_2) ((cons (i) ((@nil Z))))) 0) = i) ”
.

Definition p087_get_row_entail_wit_8_split_goal_2 := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) ,
  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
|--
  “ ((Zlength ((app (out_l_2) ((cons (i) ((@nil Z))))))) = ((2 * out_size ) + 1 )) ”
.

Definition p087_get_row_entail_wit_8_split_goal_spatial := 
forall (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 size_l 0)) /\ ((Znth r_2 size_l 0) = (Zlength ((Znth r_2 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) ,
  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
|--
  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
.

Definition p087_get_row_entail_wit_9_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (res_v: Z) (row_ptr: Z) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l_2)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l_2 0) = i)) ,
  (IntArray.seg out_data 0 (((2 * out_size ) + 1 ) + 1 ) (app (out_l_2) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= total_cells) ” 
  &&  “ ((out_size + 1 ) <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - ((j - 1 ) + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * (out_size + 1 ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (out_size + 1 ))) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ ((j - 1 ) < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < (out_size + 1 ))) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < (out_size + 1 ))) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ” 
  &&  “ forall (c_2: Z) , (((((j - 1 ) < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (out_size + 1 ))) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2))) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * (out_size + 1 ) ) out_l )
  **  (IntArray.undef_seg out_data (2 * (out_size + 1 ) ) (2 * total_cells ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_l_2: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l_2)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l_2 0) = i)) ,
  (IntArray.seg out_data 0 (((2 * out_size ) + 1 ) + 1 ) (app (out_l_2) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= total_cells) ” 
  &&  “ ((out_size + 1 ) <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - ((j - 1 ) + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * (out_size + 1 ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (out_size + 1 ))) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ ((j - 1 ) < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < (out_size + 1 ))) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < (out_size + 1 ))) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ” 
  &&  “ forall (c_2: Z) , (((((j - 1 ) < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (out_size + 1 ))) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2))) ”
  &&  (IntArray.seg out_data 0 (2 * (out_size + 1 ) ) out_l )
  **  (IntArray.undef_seg out_data (2 * (out_size + 1 ) ) (2 * total_cells ) )
).

Definition p087_get_row_entail_wit_9_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : ((Znth j (Znth i rows_l __default__List_Z) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (total_cells = (sum (size_l)))) (PreH4 : (0 <= rows_pre)) (PreH5 : (rows_pre < INT_MAX)) (PreH6 : ((Zlength (rows_l)) = rows_pre)) (PreH7 : ((Zlength (size_l)) = rows_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH9 : ((2 * total_cells ) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i < rows_pre)) (PreH12 : (row_size = (Znth i size_l 0))) (PreH13 : ((-1) <= j)) (PreH14 : (j < row_size)) (PreH15 : (0 <= out_size)) (PreH16 : (out_size <= total_cells)) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l_2 0)) /\ (((Znth (2 * k ) out_l_2 0) < i) \/ (((Znth (2 * k ) out_l_2 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l_2 0) (Znth (Znth (2 * k ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH20 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0)))))) (PreH21 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c)))) (PreH22 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) = c_2)))) ,
  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l_2 )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - ((j - 1 ) + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ ((j - 1 ) < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ” 
  &&  “ forall (c_2: Z) , (((((j - 1 ) < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2))) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
.

Definition p087_get_row_entail_wit_10 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_4: Z) (k_5: Z) (out_data: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l_2 )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= (sum ((sublist (0) ((i + 1 )) (size_l))))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < (i + 1 ))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < (i + 1 ))) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_4: Z) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
|--
  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < (i + 1 ))) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0))))) ” 
  &&  “ (out_size <= (sum ((sublist (0) ((i + 1 )) (size_l))))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre rows_l )
).

Definition p087_get_row_entail_wit_10_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_4: Z) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
|--
  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < (i + 1 ))) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l_2 0) = c))) ”
.

Definition p087_get_row_entail_wit_10_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_4: Z) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
|--
  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l_2 0) < (Znth (2 * k2 ) out_l_2 0)) \/ (((Znth (2 * k1 ) out_l_2 0) = (Znth (2 * k2 ) out_l_2 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l_2 0) > (Znth ((2 * k2 ) + 1 ) out_l_2 0))))) ”
.

Definition p087_get_row_entail_wit_10_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_4: Z) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
|--
  “ (out_size <= (sum ((sublist (0) ((i + 1 )) (size_l))))) ”
.

Definition p087_get_row_entail_wit_10_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_4: Z) (k_5: Z) (out_l_2: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 size_l 0)) /\ ((Znth r_3 size_l 0) = (Zlength ((Znth r_3 rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l_2)) = (2 * out_size ))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ (((Znth (2 * k_3 ) out_l_2 0) < i) \/ (((Znth (2 * k_3 ) out_l_2 0) = i) /\ (j < (Znth ((2 * k_3 ) + 1 ) out_l_2 0))))) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , ((((((0 <= r_4) /\ (r_4 < i)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 size_l 0))) /\ ((Znth c_2 (Znth r_4 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_4)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c_2)))) (PreH21 : forall (c_3: Z) , ((((j < c_3) /\ (c_3 < row_size)) /\ ((Znth c_3 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_5: Z) , ((((0 <= k_5) /\ (k_5 < out_size)) /\ ((Znth (2 * k_5 ) out_l_2 0) = i)) /\ ((Znth ((2 * k_5 ) + 1 ) out_l_2 0) = c_3)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
|--
  (IntPtrArray2.full lst_pre rows_pre rows_l )
.

Definition p087_get_row_return_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_4: Z) (out_data_2: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size_2: Z) (i_2: Z) (total_cells: Z)  __default__List_Z (PreH1 : (i_2 >= rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i_2)) (PreH10 : (i_2 <= rows_pre)) (PreH11 : (0 <= out_size_2)) (PreH12 : (out_size_2 <= total_cells)) (PreH13 : (out_size_2 <= (sum ((sublist (0) (i_2) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size_2 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size_2)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ ((Znth (2 * k_3 ) out_l_2 0) < i_2)) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size_2)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i_2)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size_2)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c)))) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |-> out_data_2)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |-> out_size_2)
  **  (IntArray.seg out_data_2 0 (2 * out_size_2 ) out_l_2 )
  **  (IntArray.undef_seg out_data_2 (2 * out_size_2 ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (res_v <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (sum (size_l))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < rows_pre)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , ((((((0 <= i) /\ (i < rows_pre)) /\ (0 <= j)) /\ (j < (Znth i size_l 0))) /\ ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = i)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = j))) ”
  &&  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |-> out_data)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |-> out_size)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  (IntArray.full out_data (2 * out_size ) out_l )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_4: Z) (out_data_2: Z) (res_v: Z) (out_l_2: (@list Z)) (out_size_2: Z) (i_2: Z) (total_cells: Z)  __default__List_Z (PreH1 : (i_2 >= rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i_2)) (PreH10 : (i_2 <= rows_pre)) (PreH11 : (0 <= out_size_2)) (PreH12 : (out_size_2 <= total_cells)) (PreH13 : (out_size_2 <= (sum ((sublist (0) (i_2) (size_l)))))) (PreH14 : ((Zlength (out_l_2)) = (2 * out_size_2 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < out_size_2)) -> (((((0 <= (Znth (2 * k_3 ) out_l_2 0)) /\ ((Znth (2 * k_3 ) out_l_2 0) < i_2)) /\ (0 <= (Znth ((2 * k_3 ) + 1 ) out_l_2 0))) /\ ((Znth ((2 * k_3 ) + 1 ) out_l_2 0) < (Znth (Znth (2 * k_3 ) out_l_2 0) size_l 0))) /\ ((Znth (Znth ((2 * k_3 ) + 1 ) out_l_2 0) (Znth (Znth (2 * k_3 ) out_l_2 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1_2: Z) , forall (k2_2: Z) , ((((0 <= k1_2) /\ (k1_2 < k2_2)) /\ (k2_2 < out_size_2)) -> (((Znth (2 * k1_2 ) out_l_2 0) < (Znth (2 * k2_2 ) out_l_2 0)) \/ (((Znth (2 * k1_2 ) out_l_2 0) = (Znth (2 * k2_2 ) out_l_2 0)) /\ ((Znth ((2 * k1_2 ) + 1 ) out_l_2 0) > (Znth ((2 * k2_2 ) + 1 ) out_l_2 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i_2)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_4: Z) , ((((0 <= k_4) /\ (k_4 < out_size_2)) /\ ((Znth (2 * k_4 ) out_l_2 0) = r_2)) /\ ((Znth ((2 * k_4 ) + 1 ) out_l_2 0) = c)))) ,
  (IntArray.seg out_data_2 0 (2 * out_size_2 ) out_l_2 )
  **  (IntArray.undef_seg out_data_2 (2 * out_size_2 ) (2 * total_cells ) )
|--
  EX (out_l: (@list Z)) ,
  “ (res_v <> 0) ” 
  &&  “ (out_data_2 <> 0) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 <= (sum (size_l))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size_2 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size_2)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < rows_pre)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size_2)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , ((((((0 <= i) /\ (i < rows_pre)) /\ (0 <= j)) /\ (j < (Znth i size_l 0))) /\ ((Znth j (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size_2)) /\ ((Znth (2 * k_2 ) out_l 0) = i)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = j))) ”
  &&  (IntArray.full out_data_2 (2 * out_size_2 ) out_l )
).

Definition p087_get_row_partial_solve_wit_1 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre < INT_MAX)) (PreH3 : ((Zlength (rows_l)) = rows_pre)) (PreH4 : ((Zlength (size_l)) = rows_pre)) (PreH5 : forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z))))))) (PreH6 : (0 <= (sum (size_l)))) (PreH7 : ((2 * (sum (size_l)) ) < INT_MAX)) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (i: Z) , (((0 <= i) /\ (i < rows_pre)) -> ((0 <= (Znth i size_l 0)) /\ ((Znth i size_l 0) = (Zlength ((Znth i rows_l __default__List_Z)))))) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ”
  &&  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
.

Definition p087_get_row_partial_solve_wit_2 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z)))))) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (total_cells = (sum ((sublist (0) (i) (size_l))))) ” 
  &&  “ (0 <= total_cells) ” 
  &&  “ (total_cells <= (sum (size_l))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i size_l 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre size_l )
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
.

Definition p087_get_row_partial_solve_wit_3_pure := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  ((( &( "out_data" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total_cells" ) )) # Int  |-> total_cells)
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (0 <= (total_cells * 2 )) ” 
  &&  “ ((total_cells * 2 ) < INT_MAX) ”
.

Definition p087_get_row_partial_solve_wit_3_aux := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (total_cells: Z) (i: Z)  __default__List_Z (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z))))))) (PreH7 : (0 <= (sum (size_l)))) (PreH8 : ((2 * (sum (size_l)) ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (total_cells = (sum ((sublist (0) (i) (size_l)))))) (PreH12 : (0 <= total_cells)) (PreH13 : (total_cells <= (sum (size_l)))) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
|--
  “ (0 <= (total_cells * 2 )) ” 
  &&  “ ((total_cells * 2 ) < INT_MAX) ” 
  &&  “ (i >= rows_pre) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < rows_pre)) -> ((0 <= (Znth k size_l 0)) /\ ((Znth k size_l 0) = (Zlength ((Znth k rows_l __default__List_Z)))))) ” 
  &&  “ (0 <= (sum (size_l))) ” 
  &&  “ ((2 * (sum (size_l)) ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (total_cells = (sum ((sublist (0) (i) (size_l))))) ” 
  &&  “ (0 <= total_cells) ” 
  &&  “ (total_cells <= (sum (size_l))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
.

Definition p087_get_row_partial_solve_wit_3 := p087_get_row_partial_solve_wit_3_pure -> p087_get_row_partial_solve_wit_3_aux.

Definition p087_get_row_partial_solve_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  EX (row_ptr: Z) ,
  “ (i < rows_pre) ” 
  &&  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= (sum ((sublist (0) (i) (size_l))))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ”
  &&  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth i rows_l __default__List_Z))) (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
.

Definition p087_get_row_partial_solve_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= rows_pre)) (PreH11 : (0 <= out_size)) (PreH12 : (out_size <= total_cells)) (PreH13 : (out_size <= (sum ((sublist (0) (i) (size_l)))))) (PreH14 : ((Zlength (out_l)) = (2 * out_size ))) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH16 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH17 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) ,
  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (i < rows_pre) ” 
  &&  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= (sum ((sublist (0) (i) (size_l))))) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ ((Znth (2 * k ) out_l 0) < i)) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i size_l 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre size_l )
  **  (IntPtrArray2.full lst_pre rows_pre rows_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
.

Definition p087_get_row_partial_solve_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (k_2: Z) (k_3: Z) (out_data: Z) (res_v: Z) (out_l: (@list Z)) (out_size: Z) (j: Z) (row_size: Z) (row_ptr: Z) (i: Z) (total_cells: Z)  __default__List_Z (PreH1 : (j >= 0)) (PreH2 : (total_cells = (sum (size_l)))) (PreH3 : (0 <= rows_pre)) (PreH4 : (rows_pre < INT_MAX)) (PreH5 : ((Zlength (rows_l)) = rows_pre)) (PreH6 : ((Zlength (size_l)) = rows_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH8 : ((2 * total_cells ) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i < rows_pre)) (PreH11 : (row_size = (Znth i size_l 0))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size)) (PreH14 : (0 <= out_size)) (PreH15 : (out_size <= total_cells)) (PreH16 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH17 : ((Zlength (out_l)) = (2 * out_size ))) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre)))) (PreH19 : forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0)))))) (PreH20 : forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c)))) (PreH21 : forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (j >= 0) ” 
  &&  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= total_cells) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_size)) -> (((((0 <= (Znth (2 * k ) out_l 0)) /\ (((Znth (2 * k ) out_l 0) < i) \/ (((Znth (2 * k ) out_l 0) = i) /\ (j < (Znth ((2 * k ) + 1 ) out_l 0))))) /\ (0 <= (Znth ((2 * k ) + 1 ) out_l 0))) /\ ((Znth ((2 * k ) + 1 ) out_l 0) < (Znth (Znth (2 * k ) out_l 0) size_l 0))) /\ ((Znth (Znth ((2 * k ) + 1 ) out_l 0) (Znth (Znth (2 * k ) out_l 0) rows_l __default__List_Z) 0) = x_pre))) ” 
  &&  “ forall (k1: Z) , forall (k2: Z) , ((((0 <= k1) /\ (k1 < k2)) /\ (k2 < out_size)) -> (((Znth (2 * k1 ) out_l 0) < (Znth (2 * k2 ) out_l 0)) \/ (((Znth (2 * k1 ) out_l 0) = (Znth (2 * k2 ) out_l 0)) /\ ((Znth ((2 * k1 ) + 1 ) out_l 0) > (Znth ((2 * k2 ) + 1 ) out_l 0))))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , ((((((0 <= r_2) /\ (r_2 < i)) /\ (0 <= c)) /\ (c < (Znth r_2 size_l 0))) /\ ((Znth c (Znth r_2 rows_l __default__List_Z) 0) = x_pre)) -> exists (k_2: Z) , ((((0 <= k_2) /\ (k_2 < out_size)) /\ ((Znth (2 * k_2 ) out_l 0) = r_2)) /\ ((Znth ((2 * k_2 ) + 1 ) out_l 0) = c))) ” 
  &&  “ forall (c_2: Z) , ((((j < c_2) /\ (c_2 < row_size)) /\ ((Znth c_2 (Znth i rows_l __default__List_Z) 0) = x_pre)) -> exists (k_3: Z) , ((((0 <= k_3) /\ (k_3 < out_size)) /\ ((Znth (2 * k_3 ) out_l 0) = i)) /\ ((Znth ((2 * k_3 ) + 1 ) out_l 0) = c_2))) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth i rows_l __default__List_Z) 0))
  **  (IntArray.missing_i row_ptr j 0 row_size (Znth i rows_l __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
.

Definition p087_get_row_partial_solve_wit_7 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (0 <= (out_size * 2 ))) (PreH16 : (((out_size * 2 ) + 1 ) < (2 * total_cells ))) (PreH17 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH18 : ((Zlength (out_l)) = (2 * out_size ))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
  **  (IntArray.undef_seg out_data (2 * out_size ) (2 * total_cells ) )
|--
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < total_cells) ” 
  &&  “ (0 <= (out_size * 2 )) ” 
  &&  “ (((out_size * 2 ) + 1 ) < (2 * total_cells )) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = (2 * out_size )) ”
  &&  (((out_data + ((out_size * 2 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i out_data (out_size * 2 ) (2 * out_size ) (2 * total_cells ) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 (2 * out_size ) out_l )
.

Definition p087_get_row_partial_solve_wit_8 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (size_l: (@list Z)) (rows_l: (@list (@list Z))) (res_v: Z) (row_ptr: Z) (out_l: (@list Z)) (total_cells: Z) (i: Z) (row_size: Z) (j: Z) (out_size: Z) (out_data: Z)  __default__List_Z (PreH1 : (total_cells = (sum (size_l)))) (PreH2 : (0 <= rows_pre)) (PreH3 : (rows_pre < INT_MAX)) (PreH4 : ((Zlength (rows_l)) = rows_pre)) (PreH5 : ((Zlength (size_l)) = rows_pre)) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z))))))) (PreH7 : ((2 * total_cells ) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i < rows_pre)) (PreH10 : (row_size = (Znth i size_l 0))) (PreH11 : (0 <= j)) (PreH12 : (j < row_size)) (PreH13 : (0 <= out_size)) (PreH14 : (out_size < total_cells)) (PreH15 : (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) ))) (PreH16 : ((Zlength (out_l)) = ((2 * out_size ) + 1 ))) (PreH17 : ((Znth (2 * out_size ) out_l 0) = i)) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
  **  (IntArray.undef_seg out_data ((2 * out_size ) + 1 ) (2 * total_cells ) )
|--
  “ (total_cells = (sum (size_l))) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows_l)) = rows_pre) ” 
  &&  “ ((Zlength (size_l)) = rows_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r size_l 0)) /\ ((Znth r size_l 0) = (Zlength ((Znth r rows_l __default__List_Z)))))) ” 
  &&  “ ((2 * total_cells ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size = (Znth i size_l 0)) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < row_size) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < total_cells) ” 
  &&  “ (out_size <= ((sum ((sublist (0) (i) (size_l)))) + (row_size - (j + 1 ) ) )) ” 
  &&  “ ((Zlength (out_l)) = ((2 * out_size ) + 1 )) ” 
  &&  “ ((Znth (2 * out_size ) out_l 0) = i) ”
  &&  (((out_data + (((out_size * 2 ) + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_missing_i out_data ((out_size * 2 ) + 1 ) ((2 * out_size ) + 1 ) (2 * total_cells ) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr rows_l )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size (Znth i rows_l __default__List_Z) )
  **  (IntArray.full row_sizes_pre rows_pre size_l )
  **  ((&((res_v)  # "RowResult" ->ₛ "arr")) # Ptr  |->_)
  **  ((&((res_v)  # "RowResult" ->ₛ "len")) # Int  |->_)
  **  (IntArray.seg out_data 0 ((2 * out_size ) + 1 ) out_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include int_ptr_array2_Strategy_Correct.

Axiom proof_of_p087_get_row_safety_wit_1 : p087_get_row_safety_wit_1.
Axiom proof_of_p087_get_row_safety_wit_2 : p087_get_row_safety_wit_2.
Axiom proof_of_p087_get_row_safety_wit_3 : p087_get_row_safety_wit_3.
Axiom proof_of_p087_get_row_safety_wit_4 : p087_get_row_safety_wit_4.
Axiom proof_of_p087_get_row_safety_wit_5 : p087_get_row_safety_wit_5.
Axiom proof_of_p087_get_row_safety_wit_6 : p087_get_row_safety_wit_6.
Axiom proof_of_p087_get_row_safety_wit_7 : p087_get_row_safety_wit_7.
Axiom proof_of_p087_get_row_safety_wit_8 : p087_get_row_safety_wit_8.
Axiom proof_of_p087_get_row_safety_wit_9 : p087_get_row_safety_wit_9.
Axiom proof_of_p087_get_row_safety_wit_10 : p087_get_row_safety_wit_10.
Axiom proof_of_p087_get_row_safety_wit_11 : p087_get_row_safety_wit_11.
Axiom proof_of_p087_get_row_safety_wit_12 : p087_get_row_safety_wit_12.
Axiom proof_of_p087_get_row_safety_wit_13 : p087_get_row_safety_wit_13.
Axiom proof_of_p087_get_row_safety_wit_14 : p087_get_row_safety_wit_14.
Axiom proof_of_p087_get_row_safety_wit_15 : p087_get_row_safety_wit_15.
Axiom proof_of_p087_get_row_safety_wit_16 : p087_get_row_safety_wit_16.
Axiom proof_of_p087_get_row_safety_wit_17 : p087_get_row_safety_wit_17.
Axiom proof_of_p087_get_row_safety_wit_18 : p087_get_row_safety_wit_18.
Axiom proof_of_p087_get_row_safety_wit_19 : p087_get_row_safety_wit_19.
Axiom proof_of_p087_get_row_safety_wit_20 : p087_get_row_safety_wit_20.
Axiom proof_of_p087_get_row_safety_wit_21 : p087_get_row_safety_wit_21.
Axiom proof_of_p087_get_row_safety_wit_22 : p087_get_row_safety_wit_22.
Axiom proof_of_p087_get_row_entail_wit_1 : p087_get_row_entail_wit_1.
Axiom proof_of_p087_get_row_entail_wit_2 : p087_get_row_entail_wit_2.
Axiom proof_of_p087_get_row_entail_wit_3 : p087_get_row_entail_wit_3.
Axiom proof_of_p087_get_row_entail_wit_4 : p087_get_row_entail_wit_4.
Axiom proof_of_p087_get_row_entail_wit_5 : p087_get_row_entail_wit_5.
Axiom proof_of_p087_get_row_entail_wit_6 : p087_get_row_entail_wit_6.
Axiom proof_of_p087_get_row_entail_wit_7 : p087_get_row_entail_wit_7.
Axiom proof_of_p087_get_row_entail_wit_8 : p087_get_row_entail_wit_8.
Axiom proof_of_p087_get_row_entail_wit_9_1 : p087_get_row_entail_wit_9_1.
Axiom proof_of_p087_get_row_entail_wit_9_2 : p087_get_row_entail_wit_9_2.
Axiom proof_of_p087_get_row_entail_wit_10 : p087_get_row_entail_wit_10.
Axiom proof_of_p087_get_row_return_wit_1 : p087_get_row_return_wit_1.
Axiom proof_of_p087_get_row_partial_solve_wit_1 : p087_get_row_partial_solve_wit_1.
Axiom proof_of_p087_get_row_partial_solve_wit_2 : p087_get_row_partial_solve_wit_2.
Axiom proof_of_p087_get_row_partial_solve_wit_3_pure : p087_get_row_partial_solve_wit_3_pure.
Axiom proof_of_p087_get_row_partial_solve_wit_3 : p087_get_row_partial_solve_wit_3.
Axiom proof_of_p087_get_row_partial_solve_wit_4 : p087_get_row_partial_solve_wit_4.
Axiom proof_of_p087_get_row_partial_solve_wit_5 : p087_get_row_partial_solve_wit_5.
Axiom proof_of_p087_get_row_partial_solve_wit_6 : p087_get_row_partial_solve_wit_6.
Axiom proof_of_p087_get_row_partial_solve_wit_7 : p087_get_row_partial_solve_wit_7.
Axiom proof_of_p087_get_row_partial_solve_wit_8 : p087_get_row_partial_solve_wit_8.

End VC_Correct.
