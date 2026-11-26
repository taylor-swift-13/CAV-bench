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
Require Import p156_int_to_mini_romank.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function append_roman_digit -----*)

Definition append_roman_digit_safety_wit_1 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= pos_pre)) (PreH2 : ((pos_pre + 4 ) < cap)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (0 <= digit_pre)) (PreH5 : (digit_pre <= 9)) (PreH6 : (0 <= one_pre)) (PreH7 : (one_pre <= 127)) (PreH8 : (0 <= ten_pre)) (PreH9 : (ten_pre <= 127)) (PreH10 : (0 <= five_pre)) (PreH11 : (five_pre <= 127)) (PreH12 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_roman_digit_safety_wit_2 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 0)) (PreH2 : (0 <= pos_pre)) (PreH3 : ((pos_pre + 4 ) < cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (0 <= digit_pre)) (PreH6 : (digit_pre <= 9)) (PreH7 : (0 <= one_pre)) (PreH8 : (one_pre <= 127)) (PreH9 : (0 <= ten_pre)) (PreH10 : (ten_pre <= 127)) (PreH11 : (0 <= five_pre)) (PreH12 : (five_pre <= 127)) (PreH13 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_3 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_4 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_5 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_6 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 2)) (PreH2 : (digit_pre <> 1)) (PreH3 : (digit_pre <> 0)) (PreH4 : (0 <= pos_pre)) (PreH5 : ((pos_pre + 4 ) < cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (0 <= digit_pre)) (PreH8 : (digit_pre <= 9)) (PreH9 : (0 <= one_pre)) (PreH10 : (one_pre <= 127)) (PreH11 : (0 <= ten_pre)) (PreH12 : (ten_pre <= 127)) (PreH13 : (0 <= five_pre)) (PreH14 : (five_pre <= 127)) (PreH15 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_7 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 2)) (PreH2 : (digit_pre <> 1)) (PreH3 : (digit_pre <> 0)) (PreH4 : (0 <= pos_pre)) (PreH5 : ((pos_pre + 4 ) < cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (0 <= digit_pre)) (PreH8 : (digit_pre <= 9)) (PreH9 : (0 <= one_pre)) (PreH10 : (one_pre <= 127)) (PreH11 : (0 <= ten_pre)) (PreH12 : (ten_pre <= 127)) (PreH13 : (0 <= five_pre)) (PreH14 : (five_pre <= 127)) (PreH15 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_8 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_9 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_10 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 2)) (PreH2 : (digit_pre <> 1)) (PreH3 : (digit_pre <> 0)) (PreH4 : (0 <= pos_pre)) (PreH5 : ((pos_pre + 4 ) < cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (0 <= digit_pre)) (PreH8 : (digit_pre <= 9)) (PreH9 : (0 <= one_pre)) (PreH10 : (one_pre <= 127)) (PreH11 : (0 <= ten_pre)) (PreH12 : (ten_pre <= 127)) (PreH13 : (0 <= five_pre)) (PreH14 : (five_pre <= 127)) (PreH15 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_11 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 3)) (PreH2 : (digit_pre <> 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_12 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 3)) (PreH2 : (digit_pre <> 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_13 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_14 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_15 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_16 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_17 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 3)) (PreH2 : (digit_pre <> 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition append_roman_digit_safety_wit_18 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 4)) (PreH2 : (digit_pre <> 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_19 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 4)) (PreH2 : (digit_pre <> 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_20 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_21 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_22 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 4)) (PreH2 : (digit_pre <> 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition append_roman_digit_safety_wit_23 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_24 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_25 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition append_roman_digit_safety_wit_26 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 6)) (PreH2 : (digit_pre <> 5)) (PreH3 : (digit_pre <> 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_27 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 6)) (PreH2 : (digit_pre <> 5)) (PreH3 : (digit_pre <> 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_28 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_29 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_30 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 6)) (PreH2 : (digit_pre <> 5)) (PreH3 : (digit_pre <> 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition append_roman_digit_safety_wit_31 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 7)) (PreH2 : (digit_pre <> 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_32 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 7)) (PreH2 : (digit_pre <> 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_33 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_34 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_35 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_36 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_37 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 7)) (PreH2 : (digit_pre <> 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
  **  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition append_roman_digit_safety_wit_38 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_39 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_40 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_41 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_safety_wit_42 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 8)) (PreH4 : (digit_pre <> 7)) (PreH5 : (digit_pre <> 6)) (PreH6 : (digit_pre <> 5)) (PreH7 : (digit_pre <> 4)) (PreH8 : (digit_pre <> 3)) (PreH9 : (digit_pre <> 2)) (PreH10 : (digit_pre <> 1)) (PreH11 : (digit_pre <> 0)) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + 4 ) < cap)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (0 <= digit_pre)) (PreH16 : (digit_pre <= 9)) (PreH17 : (0 <= one_pre)) (PreH18 : (one_pre <= 127)) (PreH19 : (0 <= ten_pre)) (PreH20 : (ten_pre <= 127)) (PreH21 : (0 <= five_pre)) (PreH22 : (five_pre <= 127)) (PreH23 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 3 )) ”
.

Definition append_roman_digit_safety_wit_43 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 8)) (PreH4 : (digit_pre <> 7)) (PreH5 : (digit_pre <> 6)) (PreH6 : (digit_pre <> 5)) (PreH7 : (digit_pre <> 4)) (PreH8 : (digit_pre <> 3)) (PreH9 : (digit_pre <> 2)) (PreH10 : (digit_pre <> 1)) (PreH11 : (digit_pre <> 0)) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + 4 ) < cap)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (0 <= digit_pre)) (PreH16 : (digit_pre <= 9)) (PreH17 : (0 <= one_pre)) (PreH18 : (one_pre <= 127)) (PreH19 : (0 <= ten_pre)) (PreH20 : (ten_pre <= 127)) (PreH21 : (0 <= five_pre)) (PreH22 : (five_pre <= 127)) (PreH23 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition append_roman_digit_safety_wit_44 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH3 : (0 <= (pos_pre + 1 ))) (PreH4 : (digit_pre = 8)) (PreH5 : (digit_pre <> 7)) (PreH6 : (digit_pre <> 6)) (PreH7 : (digit_pre <> 5)) (PreH8 : (digit_pre <> 4)) (PreH9 : (digit_pre <> 3)) (PreH10 : (digit_pre <> 2)) (PreH11 : (digit_pre <> 1)) (PreH12 : (digit_pre <> 0)) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + 4 ) < cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (0 <= digit_pre)) (PreH17 : (digit_pre <= 9)) (PreH18 : (0 <= one_pre)) (PreH19 : (one_pre <= 127)) (PreH20 : (0 <= ten_pre)) (PreH21 : (ten_pre <= 127)) (PreH22 : (0 <= five_pre)) (PreH23 : (five_pre <= 127)) (PreH24 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) (app ((app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 4 )) ”
.

Definition append_roman_digit_safety_wit_45 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH3 : (0 <= (pos_pre + 1 ))) (PreH4 : (digit_pre = 8)) (PreH5 : (digit_pre <> 7)) (PreH6 : (digit_pre <> 6)) (PreH7 : (digit_pre <> 5)) (PreH8 : (digit_pre <> 4)) (PreH9 : (digit_pre <> 3)) (PreH10 : (digit_pre <> 2)) (PreH11 : (digit_pre <> 1)) (PreH12 : (digit_pre <> 0)) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + 4 ) < cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (0 <= digit_pre)) (PreH17 : (digit_pre <= 9)) (PreH18 : (0 <= one_pre)) (PreH19 : (one_pre <= 127)) (PreH20 : (0 <= ten_pre)) (PreH21 : (ten_pre <= 127)) (PreH22 : (0 <= five_pre)) (PreH23 : (five_pre <= 127)) (PreH24 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) (app ((app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition append_roman_digit_safety_wit_46 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 1 )) ”
.

Definition append_roman_digit_safety_wit_47 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition append_roman_digit_safety_wit_48 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre <> 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (ten_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ ((pos_pre + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + 2 )) ”
.

Definition append_roman_digit_safety_wit_49 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre <> 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (ten_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "one" ) )) # Int  |-> one_pre)
  **  ((( &( "ten" ) )) # Int  |-> ten_pre)
  **  ((( &( "five" ) )) # Int  |-> five_pre)
  **  ((( &( "digit" ) )) # Int  |-> digit_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition append_roman_digit_return_wit_1 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre <> 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (ten_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre <> 8)) (PreH4 : (digit_pre <> 7)) (PreH5 : (digit_pre <> 6)) (PreH6 : (digit_pre <> 5)) (PreH7 : (digit_pre <> 4)) (PreH8 : (digit_pre <> 3)) (PreH9 : (digit_pre <> 2)) (PreH10 : (digit_pre <> 1)) (PreH11 : (digit_pre <> 0)) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + 4 ) < cap)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (0 <= digit_pre)) (PreH16 : (digit_pre <= 9)) (PreH17 : (0 <= one_pre)) (PreH18 : (one_pre <= 127)) (PreH19 : (0 <= ten_pre)) (PreH20 : (ten_pre <= 127)) (PreH21 : (0 <= five_pre)) (PreH22 : (five_pre <= 127)) (PreH23 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (ten_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_2 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH3 : (0 <= (pos_pre + 1 ))) (PreH4 : (digit_pre = 8)) (PreH5 : (digit_pre <> 7)) (PreH6 : (digit_pre <> 6)) (PreH7 : (digit_pre <> 5)) (PreH8 : (digit_pre <> 4)) (PreH9 : (digit_pre <> 3)) (PreH10 : (digit_pre <> 2)) (PreH11 : (digit_pre <> 1)) (PreH12 : (digit_pre <> 0)) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + 4 ) < cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (0 <= digit_pre)) (PreH17 : (digit_pre <= 9)) (PreH18 : (0 <= one_pre)) (PreH19 : (one_pre <= 127)) (PreH20 : (0 <= ten_pre)) (PreH21 : (ten_pre <= 127)) (PreH22 : (0 <= five_pre)) (PreH23 : (five_pre <= 127)) (PreH24 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) (app ((app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 4 )) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ ((pos_pre + 4 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 4 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 4 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH3 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH4 : (0 <= (pos_pre + 1 ))) (PreH5 : (digit_pre = 8)) (PreH6 : (digit_pre <> 7)) (PreH7 : (digit_pre <> 6)) (PreH8 : (digit_pre <> 5)) (PreH9 : (digit_pre <> 4)) (PreH10 : (digit_pre <> 3)) (PreH11 : (digit_pre <> 2)) (PreH12 : (digit_pre <> 1)) (PreH13 : (digit_pre <> 0)) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + 4 ) < cap)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (0 <= digit_pre)) (PreH18 : (digit_pre <= 9)) (PreH19 : (0 <= one_pre)) (PreH20 : (one_pre <= 127)) (PreH21 : (0 <= ten_pre)) (PreH22 : (ten_pre <= 127)) (PreH23 : (0 <= five_pre)) (PreH24 : (five_pre <= 127)) (PreH25 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((((pos_pre + 1 ) + 1 ) + 1 ) + 1 ) (app ((app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 4 )) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ ((pos_pre + 4 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 4 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_3 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < cap) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 3 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH3 : (0 <= (pos_pre + 1 ))) (PreH4 : (digit_pre = 7)) (PreH5 : (digit_pre <> 6)) (PreH6 : (digit_pre <> 5)) (PreH7 : (digit_pre <> 4)) (PreH8 : (digit_pre <> 3)) (PreH9 : (digit_pre <> 2)) (PreH10 : (digit_pre <> 1)) (PreH11 : (digit_pre <> 0)) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + 4 ) < cap)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (0 <= digit_pre)) (PreH16 : (digit_pre <= 9)) (PreH17 : (0 <= one_pre)) (PreH18 : (one_pre <= 127)) (PreH19 : (0 <= ten_pre)) (PreH20 : (ten_pre <= 127)) (PreH21 : (0 <= five_pre)) (PreH22 : (five_pre <= 127)) (PreH23 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < cap) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_4 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_5 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 1 )) ” 
  &&  “ ((pos_pre + 1 ) < cap) ” 
  &&  “ ((pos_pre + 1 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  TT && emp 
|--
  EX (chunk: (@list Z)) ,
  “ ((app (prefix) ((cons (five_pre) ((@nil Z))))) = (app (prefix) (chunk))) ” 
  &&  “ (roman_digit one_pre ten_pre five_pre 5 chunk ) ” 
  &&  “ ((Zlength (prefix)) <= ((Zlength (prefix)) + 1 )) ” 
  &&  “ (((Zlength (prefix)) + 1 ) < cap) ” 
  &&  “ (((Zlength (prefix)) + 1 ) = ((Zlength (prefix)) + (Zlength (chunk)) )) ”
  &&  emp
).

Definition append_roman_digit_return_wit_6 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (five_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_7 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < cap) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 3 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (((pos_pre + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH3 : (0 <= (pos_pre + 1 ))) (PreH4 : (digit_pre = 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 3 )) ” 
  &&  “ ((pos_pre + 3 ) < cap) ” 
  &&  “ ((pos_pre + 3 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 3 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_8 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 2 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 2 )) ” 
  &&  “ ((pos_pre + 2 ) < cap) ” 
  &&  “ ((pos_pre + 2 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 2 ) (app (prefix) (chunk)) )
).

Definition append_roman_digit_return_wit_9 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= (pos_pre + 1 )) ” 
  &&  “ ((pos_pre + 1 ) < cap) ” 
  &&  “ ((pos_pre + 1 ) = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  TT && emp 
|--
  EX (chunk: (@list Z)) ,
  “ ((app (prefix) ((cons (one_pre) ((@nil Z))))) = (app (prefix) (chunk))) ” 
  &&  “ (roman_digit one_pre ten_pre five_pre 1 chunk ) ” 
  &&  “ ((Zlength (prefix)) <= ((Zlength (prefix)) + 1 )) ” 
  &&  “ (((Zlength (prefix)) + 1 ) < cap) ” 
  &&  “ (((Zlength (prefix)) + 1 ) = ((Zlength (prefix)) + (Zlength (chunk)) )) ”
  &&  emp
).

Definition append_roman_digit_return_wit_10 := 
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 0)) (PreH2 : (0 <= pos_pre)) (PreH3 : ((pos_pre + 4 ) < cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (0 <= digit_pre)) (PreH6 : (digit_pre <= 9)) (PreH7 : (0 <= one_pre)) (PreH8 : (one_pre <= 127)) (PreH9 : (0 <= ten_pre)) (PreH10 : (ten_pre <= 127)) (PreH11 : (0 <= five_pre)) (PreH12 : (five_pre <= 127)) (PreH13 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  EX (chunk: (@list Z)) ,
  “ (roman_digit one_pre ten_pre five_pre digit_pre chunk ) ” 
  &&  “ (pos_pre <= pos_pre) ” 
  &&  “ (pos_pre < cap) ” 
  &&  “ (pos_pre = (pos_pre + (Zlength (chunk)) )) ”
  &&  (CharArray.full out_pre pos_pre (app (prefix) (chunk)) )
  **  (CharArray.undef_seg out_pre pos_pre cap )
) \/
(
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 0)) (PreH2 : (0 <= pos_pre)) (PreH3 : ((pos_pre + 4 ) < cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (0 <= digit_pre)) (PreH6 : (digit_pre <= 9)) (PreH7 : (0 <= one_pre)) (PreH8 : (one_pre <= 127)) (PreH9 : (0 <= ten_pre)) (PreH10 : (ten_pre <= 127)) (PreH11 : (0 <= five_pre)) (PreH12 : (five_pre <= 127)) (PreH13 : ((Zlength (prefix)) = pos_pre)) ,
  TT && emp 
|--
  EX (chunk: (@list Z)) ,
  “ (prefix = (app (prefix) (chunk))) ” 
  &&  “ (roman_digit one_pre ten_pre five_pre 0 chunk ) ” 
  &&  “ ((Zlength (prefix)) <= (Zlength (prefix))) ” 
  &&  “ ((Zlength (prefix)) < cap) ” 
  &&  “ ((Zlength (prefix)) = ((Zlength (prefix)) + (Zlength (chunk)) )) ”
  &&  emp
).

Definition append_roman_digit_partial_solve_wit_1 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 1)) (PreH2 : (digit_pre <> 0)) (PreH3 : (0 <= pos_pre)) (PreH4 : ((pos_pre + 4 ) < cap)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (0 <= digit_pre)) (PreH7 : (digit_pre <= 9)) (PreH8 : (0 <= one_pre)) (PreH9 : (one_pre <= 127)) (PreH10 : (0 <= ten_pre)) (PreH11 : (ten_pre <= 127)) (PreH12 : (0 <= five_pre)) (PreH13 : (five_pre <= 127)) (PreH14 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_2 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 2)) (PreH2 : (digit_pre <> 1)) (PreH3 : (digit_pre <> 0)) (PreH4 : (0 <= pos_pre)) (PreH5 : ((pos_pre + 4 ) < cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (0 <= digit_pre)) (PreH8 : (digit_pre <= 9)) (PreH9 : (0 <= one_pre)) (PreH10 : (one_pre <= 127)) (PreH11 : (0 <= ten_pre)) (PreH12 : (ten_pre <= 127)) (PreH13 : (0 <= five_pre)) (PreH14 : (five_pre <= 127)) (PreH15 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_3 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 2)) (PreH2 : (digit_pre <> 1)) (PreH3 : (digit_pre <> 0)) (PreH4 : (0 <= pos_pre)) (PreH5 : ((pos_pre + 4 ) < cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (0 <= digit_pre)) (PreH8 : (digit_pre <= 9)) (PreH9 : (0 <= one_pre)) (PreH10 : (one_pre <= 127)) (PreH11 : (0 <= ten_pre)) (PreH12 : (ten_pre <= 127)) (PreH13 : (0 <= five_pre)) (PreH14 : (five_pre <= 127)) (PreH15 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_4 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 3)) (PreH2 : (digit_pre <> 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_5 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 3)) (PreH2 : (digit_pre <> 2)) (PreH3 : (digit_pre <> 1)) (PreH4 : (digit_pre <> 0)) (PreH5 : (0 <= pos_pre)) (PreH6 : ((pos_pre + 4 ) < cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (0 <= digit_pre)) (PreH9 : (digit_pre <= 9)) (PreH10 : (0 <= one_pre)) (PreH11 : (one_pre <= 127)) (PreH12 : (0 <= ten_pre)) (PreH13 : (ten_pre <= 127)) (PreH14 : (0 <= five_pre)) (PreH15 : (five_pre <= 127)) (PreH16 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_6 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  “ (0 <= ((pos_pre + 1 ) + 1 )) ” 
  &&  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) cap )
  **  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_7 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 4)) (PreH2 : (digit_pre <> 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_8 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 4)) (PreH2 : (digit_pre <> 3)) (PreH3 : (digit_pre <> 2)) (PreH4 : (digit_pre <> 1)) (PreH5 : (digit_pre <> 0)) (PreH6 : (0 <= pos_pre)) (PreH7 : ((pos_pre + 4 ) < cap)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (0 <= digit_pre)) (PreH10 : (digit_pre <= 9)) (PreH11 : (0 <= one_pre)) (PreH12 : (one_pre <= 127)) (PreH13 : (0 <= ten_pre)) (PreH14 : (ten_pre <= 127)) (PreH15 : (0 <= five_pre)) (PreH16 : (five_pre <= 127)) (PreH17 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_9 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 5)) (PreH2 : (digit_pre <> 4)) (PreH3 : (digit_pre <> 3)) (PreH4 : (digit_pre <> 2)) (PreH5 : (digit_pre <> 1)) (PreH6 : (digit_pre <> 0)) (PreH7 : (0 <= pos_pre)) (PreH8 : ((pos_pre + 4 ) < cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (0 <= digit_pre)) (PreH11 : (digit_pre <= 9)) (PreH12 : (0 <= one_pre)) (PreH13 : (one_pre <= 127)) (PreH14 : (0 <= ten_pre)) (PreH15 : (ten_pre <= 127)) (PreH16 : (0 <= five_pre)) (PreH17 : (five_pre <= 127)) (PreH18 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_10 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 6)) (PreH2 : (digit_pre <> 5)) (PreH3 : (digit_pre <> 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_11 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 6)) (PreH2 : (digit_pre <> 5)) (PreH3 : (digit_pre <> 4)) (PreH4 : (digit_pre <> 3)) (PreH5 : (digit_pre <> 2)) (PreH6 : (digit_pre <> 1)) (PreH7 : (digit_pre <> 0)) (PreH8 : (0 <= pos_pre)) (PreH9 : ((pos_pre + 4 ) < cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (0 <= digit_pre)) (PreH12 : (digit_pre <= 9)) (PreH13 : (0 <= one_pre)) (PreH14 : (one_pre <= 127)) (PreH15 : (0 <= ten_pre)) (PreH16 : (ten_pre <= 127)) (PreH17 : (0 <= five_pre)) (PreH18 : (five_pre <= 127)) (PreH19 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_12 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 7)) (PreH2 : (digit_pre <> 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_13 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 7)) (PreH2 : (digit_pre <> 6)) (PreH3 : (digit_pre <> 5)) (PreH4 : (digit_pre <> 4)) (PreH5 : (digit_pre <> 3)) (PreH6 : (digit_pre <> 2)) (PreH7 : (digit_pre <> 1)) (PreH8 : (digit_pre <> 0)) (PreH9 : (0 <= pos_pre)) (PreH10 : ((pos_pre + 4 ) < cap)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (0 <= digit_pre)) (PreH13 : (digit_pre <= 9)) (PreH14 : (0 <= one_pre)) (PreH15 : (one_pre <= 127)) (PreH16 : (0 <= ten_pre)) (PreH17 : (ten_pre <= 127)) (PreH18 : (0 <= five_pre)) (PreH19 : (five_pre <= 127)) (PreH20 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_14 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  “ (0 <= ((pos_pre + 1 ) + 1 )) ” 
  &&  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) cap )
  **  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_15 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_16 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre = 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (five_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_17 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= (pos_pre + 1 ))) (PreH2 : (digit_pre = 8)) (PreH3 : (digit_pre <> 7)) (PreH4 : (digit_pre <> 6)) (PreH5 : (digit_pre <> 5)) (PreH6 : (digit_pre <> 4)) (PreH7 : (digit_pre <> 3)) (PreH8 : (digit_pre <> 2)) (PreH9 : (digit_pre <> 1)) (PreH10 : (digit_pre <> 0)) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + 4 ) < cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (0 <= digit_pre)) (PreH15 : (digit_pre <= 9)) (PreH16 : (0 <= one_pre)) (PreH17 : (one_pre <= 127)) (PreH18 : (0 <= ten_pre)) (PreH19 : (ten_pre <= 127)) (PreH20 : (0 <= five_pre)) (PreH21 : (five_pre <= 127)) (PreH22 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre ((pos_pre + 1 ) + 1 ) cap )
|--
  “ (0 <= ((pos_pre + 1 ) + 1 )) ” 
  &&  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 2 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 2 ) ((pos_pre + 1 ) + 1 ) cap )
  **  (CharArray.full out_pre ((pos_pre + 1 ) + 1 ) (app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_18 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (0 <= ((pos_pre + 1 ) + 1 ))) (PreH2 : (0 <= (pos_pre + 1 ))) (PreH3 : (digit_pre = 8)) (PreH4 : (digit_pre <> 7)) (PreH5 : (digit_pre <> 6)) (PreH6 : (digit_pre <> 5)) (PreH7 : (digit_pre <> 4)) (PreH8 : (digit_pre <> 3)) (PreH9 : (digit_pre <> 2)) (PreH10 : (digit_pre <> 1)) (PreH11 : (digit_pre <> 0)) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + 4 ) < cap)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (0 <= digit_pre)) (PreH16 : (digit_pre <= 9)) (PreH17 : (0 <= one_pre)) (PreH18 : (one_pre <= 127)) (PreH19 : (0 <= ten_pre)) (PreH20 : (ten_pre <= 127)) (PreH21 : (0 <= five_pre)) (PreH22 : (five_pre <= 127)) (PreH23 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (((pos_pre + 1 ) + 1 ) + 1 ) cap )
|--
  “ (0 <= (((pos_pre + 1 ) + 1 ) + 1 )) ” 
  &&  “ (0 <= ((pos_pre + 1 ) + 1 )) ” 
  &&  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre = 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 3 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 3 ) (((pos_pre + 1 ) + 1 ) + 1 ) cap )
  **  (CharArray.full out_pre (((pos_pre + 1 ) + 1 ) + 1 ) (app ((app ((app (prefix) ((cons (five_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z)))))) ((cons (one_pre) ((@nil Z))))) )
.

Definition append_roman_digit_partial_solve_wit_19 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre pos_pre prefix )
  **  (CharArray.undef_seg out_pre pos_pre cap )
|--
  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + (pos_pre * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre pos_pre pos_pre cap )
  **  (CharArray.full out_pre pos_pre prefix )
.

Definition append_roman_digit_partial_solve_wit_20 := 
forall (digit_pre: Z) (five_pre: Z) (ten_pre: Z) (one_pre: Z) (pos_pre: Z) (out_pre: Z) (cap: Z) (prefix: (@list Z)) (PreH1 : (digit_pre <> 8)) (PreH2 : (digit_pre <> 7)) (PreH3 : (digit_pre <> 6)) (PreH4 : (digit_pre <> 5)) (PreH5 : (digit_pre <> 4)) (PreH6 : (digit_pre <> 3)) (PreH7 : (digit_pre <> 2)) (PreH8 : (digit_pre <> 1)) (PreH9 : (digit_pre <> 0)) (PreH10 : (0 <= pos_pre)) (PreH11 : ((pos_pre + 4 ) < cap)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (0 <= digit_pre)) (PreH14 : (digit_pre <= 9)) (PreH15 : (0 <= one_pre)) (PreH16 : (one_pre <= 127)) (PreH17 : (0 <= ten_pre)) (PreH18 : (ten_pre <= 127)) (PreH19 : (0 <= five_pre)) (PreH20 : (five_pre <= 127)) (PreH21 : ((Zlength (prefix)) = pos_pre)) ,
  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
  **  (CharArray.undef_seg out_pre (pos_pre + 1 ) cap )
|--
  “ (0 <= (pos_pre + 1 )) ” 
  &&  “ (digit_pre <> 8) ” 
  &&  “ (digit_pre <> 7) ” 
  &&  “ (digit_pre <> 6) ” 
  &&  “ (digit_pre <> 5) ” 
  &&  “ (digit_pre <> 4) ” 
  &&  “ (digit_pre <> 3) ” 
  &&  “ (digit_pre <> 2) ” 
  &&  “ (digit_pre <> 1) ” 
  &&  “ (digit_pre <> 0) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + 4 ) < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= digit_pre) ” 
  &&  “ (digit_pre <= 9) ” 
  &&  “ (0 <= one_pre) ” 
  &&  “ (one_pre <= 127) ” 
  &&  “ (0 <= ten_pre) ” 
  &&  “ (ten_pre <= 127) ” 
  &&  “ (0 <= five_pre) ” 
  &&  “ (five_pre <= 127) ” 
  &&  “ ((Zlength (prefix)) = pos_pre) ”
  &&  (((out_pre + ((pos_pre + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out_pre (pos_pre + 1 ) (pos_pre + 1 ) cap )
  **  (CharArray.full out_pre (pos_pre + 1 ) (app (prefix) ((cons (one_pre) ((@nil Z))))) )
.

(*----- Function p156_int_to_mini_romank -----*)

Definition p156_int_to_mini_romank_safety_wit_1 := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_2 := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "h" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_3 := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_4 := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "o" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_5 := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (64 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 64) ”
.

Definition p156_int_to_mini_romank_safety_wit_6 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (1 <= number_pre)) (PreH3 : (number_pre <= 1000)) (PreH4 : (problem_156_pre number_pre )) ,
  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (1000 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition p156_int_to_mini_romank_safety_wit_7 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_8 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (CharArray.undef_full retval 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (109 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 109) ”
.

Definition p156_int_to_mini_romank_safety_wit_9 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
  **  (CharArray.undef_seg retval 1 64 )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p156_int_to_mini_romank_safety_wit_10 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number ÷ 100 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_11 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((number <> (INT_MIN)) \/ (100 <> (-1))) ” 
  &&  “ (100 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_12 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_13 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_14 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_15 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (109 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 109) ”
.

Definition p156_int_to_mini_romank_safety_wit_16 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p156_int_to_mini_romank_safety_wit_17 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number ÷ 10 ) <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_18 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((number <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_19 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_20 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_21 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_22 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (99 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 99) ”
.

Definition p156_int_to_mini_romank_safety_wit_23 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p156_int_to_mini_romank_safety_wit_24 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((number <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p156_int_to_mini_romank_safety_wit_25 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p156_int_to_mini_romank_safety_wit_26 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p156_int_to_mini_romank_safety_wit_27 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p156_int_to_mini_romank_safety_wit_28 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (118 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 118) ”
.

Definition p156_int_to_mini_romank_safety_wit_29 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = (number % ( 10 ) ))) (PreH7 : (0 <= k)) (PreH8 : (k < 64)) (PreH9 : ((Zlength ((roman_output_list (number_pre)))) = k)) (PreH10 : (roman_output number_pre (roman_output_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_output_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p156_int_to_mini_romank_entail_wit_1_1 := 
(
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
  **  (CharArray.undef_seg retval 1 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number_pre = number_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = 1) ” 
  &&  “ (roman_thousand number_pre (roman_thousand_list (number_pre)) ) ”
  &&  (CharArray.full retval 1 (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg retval 1 64 )
) \/
(
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
|--
  “ (roman_thousand 1000 (roman_thousand_list (1000)) ) ” 
  &&  “ ((Zlength ((roman_thousand_list (1000)))) = 1) ”
  &&  (CharArray.full retval 1 (roman_thousand_list (number_pre)) )
).

Definition p156_int_to_mini_romank_entail_wit_1_1_split_goal_1 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
|--
  “ (roman_thousand 1000 (roman_thousand_list (1000)) ) ”
.

Definition p156_int_to_mini_romank_entail_wit_1_1_split_goal_2 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
|--
  “ ((Zlength ((roman_thousand_list (1000)))) = 1) ”
.

Definition p156_int_to_mini_romank_entail_wit_1_1_split_goal_spatial := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 109)
|--
  (CharArray.full retval 1 (roman_thousand_list (number_pre)) )
.

Definition p156_int_to_mini_romank_entail_wit_1_2 := 
(
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre <> 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (CharArray.undef_full retval 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number_pre = number_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = 0) ” 
  &&  “ (roman_thousand number_pre (roman_thousand_list (number_pre)) ) ”
  &&  (CharArray.full retval 0 (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg retval 0 64 )
) \/
(
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre <> 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  TT && emp 
|--
  “ (roman_thousand number_pre (roman_thousand_list (number_pre)) ) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = 0) ” 
  &&  “ ((roman_thousand_list (number_pre)) = (@nil Z)) ”
  &&  emp
).

Definition p156_int_to_mini_romank_entail_wit_1_2_split_goal_1 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre <> 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (roman_thousand number_pre (roman_thousand_list (number_pre)) )
.

Definition p156_int_to_mini_romank_entail_wit_1_2_split_goal_2 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre <> 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  ((Zlength ((roman_thousand_list (number_pre)))) = 0)
.

Definition p156_int_to_mini_romank_entail_wit_1_2_split_goal_3 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre <> 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  ((roman_thousand_list (number_pre)) = (@nil Z))
.

Definition p156_int_to_mini_romank_entail_wit_2 := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 99 109 100 ((number ÷ 100 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = 0)) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH12 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  (CharArray.full out retval (app ((roman_thousand_list (number_pre))) (chunk)) )
  **  (CharArray.undef_seg out retval 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (((number ÷ 100 ) % ( 10 ) ) = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (t = 0) ” 
  &&  “ (o = 0) ” 
  &&  “ ((Zlength ((roman_prefix1_list (number_pre)))) = retval) ” 
  &&  “ (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) ) ”
  &&  (CharArray.full out retval (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out retval 64 )
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 99 109 100 ((number ÷ 100 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = 0)) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH12 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  TT && emp 
|--
  “ (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) ) ” 
  &&  “ ((Zlength ((roman_prefix1_list (number_pre)))) = retval) ” 
  &&  “ ((app ((roman_thousand_list (number_pre))) (chunk)) = (roman_prefix1_list (number_pre))) ”
  &&  emp
).

Definition p156_int_to_mini_romank_entail_wit_2_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 99 109 100 ((number ÷ 100 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = 0)) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH12 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )
.

Definition p156_int_to_mini_romank_entail_wit_2_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 99 109 100 ((number ÷ 100 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = 0)) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH12 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((Zlength ((roman_prefix1_list (number_pre)))) = retval)
.

Definition p156_int_to_mini_romank_entail_wit_2_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 99 109 100 ((number ÷ 100 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = 0)) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH12 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((app ((roman_thousand_list (number_pre))) (chunk)) = (roman_prefix1_list (number_pre)))
.

Definition p156_int_to_mini_romank_entail_wit_3 := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 120 99 108 ((number ÷ 10 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH12 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  (CharArray.full out retval (app ((roman_prefix1_list (number_pre))) (chunk)) )
  **  (CharArray.undef_seg out retval 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (((number ÷ 10 ) % ( 10 ) ) = ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (o = 0) ” 
  &&  “ ((Zlength ((roman_prefix2_list (number_pre)))) = retval) ” 
  &&  “ (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) ) ”
  &&  (CharArray.full out retval (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out retval 64 )
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 120 99 108 ((number ÷ 10 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH12 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  TT && emp 
|--
  “ (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) ) ” 
  &&  “ ((Zlength ((roman_prefix2_list (number_pre)))) = retval) ” 
  &&  “ ((app ((roman_prefix1_list (number_pre))) (chunk)) = (roman_prefix2_list (number_pre))) ”
  &&  emp
).

Definition p156_int_to_mini_romank_entail_wit_3_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 120 99 108 ((number ÷ 10 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH12 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )
.

Definition p156_int_to_mini_romank_entail_wit_3_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 120 99 108 ((number ÷ 10 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH12 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((Zlength ((roman_prefix2_list (number_pre)))) = retval)
.

Definition p156_int_to_mini_romank_entail_wit_3_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 120 99 108 ((number ÷ 10 ) % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = 0)) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH12 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((app ((roman_prefix1_list (number_pre))) (chunk)) = (roman_prefix2_list (number_pre)))
.

Definition p156_int_to_mini_romank_entail_wit_4 := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  (CharArray.full out retval (app ((roman_prefix2_list (number_pre))) (chunk)) )
  **  (CharArray.undef_seg out retval 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (t = ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((number % ( 10 ) ) = (number % ( 10 ) )) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 64) ” 
  &&  “ ((Zlength ((roman_output_list (number_pre)))) = retval) ” 
  &&  “ (roman_output number_pre (roman_output_list (number_pre)) ) ”
  &&  (CharArray.full out retval (roman_output_list (number_pre)) )
  **  (CharArray.undef_seg out retval 64 )
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  TT && emp 
|--
  “ (roman_output number_pre (roman_output_list (number_pre)) ) ” 
  &&  “ ((Zlength ((roman_output_list (number_pre)))) = retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((app ((roman_prefix2_list (number_pre))) (chunk)) = (roman_output_list (number_pre))) ”
  &&  emp
).

Definition p156_int_to_mini_romank_entail_wit_4_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  (roman_output number_pre (roman_output_list (number_pre)) )
.

Definition p156_int_to_mini_romank_entail_wit_4_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((Zlength ((roman_output_list (number_pre)))) = retval)
.

Definition p156_int_to_mini_romank_entail_wit_4_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  (0 <= retval)
.

Definition p156_int_to_mini_romank_entail_wit_4_split_goal_4 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (chunk: (@list Z)) (retval: Z) (PreH1 : (roman_digit 105 120 118 (number % ( 10 ) ) chunk )) (PreH2 : (k <= retval)) (PreH3 : (retval < 64)) (PreH4 : (retval = (k + (Zlength (chunk)) ))) (PreH5 : (1 <= number_pre)) (PreH6 : (number_pre <= 1000)) (PreH7 : (number = number_pre)) (PreH8 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH9 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH10 : (o = 0)) (PreH11 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH12 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((app ((roman_prefix2_list (number_pre))) (chunk)) = (roman_output_list (number_pre)))
.

Definition p156_int_to_mini_romank_return_wit_1 := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k_2: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = (number % ( 10 ) ))) (PreH7 : (0 <= k_2)) (PreH8 : (k_2 < 64)) (PreH9 : ((Zlength ((roman_output_list (number_pre)))) = k_2)) (PreH10 : (roman_output number_pre (roman_output_list (number_pre)) )) ,
  (CharArray.full out (k_2 + 1 ) (app ((roman_output_list (number_pre))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) 64 )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < 64) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_156_spec number_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k_2: Z) (out: Z) (PreH1 : (0 <= (k_2 + 1 ))) (PreH2 : (1 <= number_pre)) (PreH3 : (number_pre <= 1000)) (PreH4 : (number = number_pre)) (PreH5 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH6 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH7 : (o = (number % ( 10 ) ))) (PreH8 : (0 <= k_2)) (PreH9 : (k_2 < 64)) (PreH10 : ((Zlength ((roman_output_list (number_pre)))) = k_2)) (PreH11 : (roman_output number_pre (roman_output_list (number_pre)) )) ,
  (CharArray.full out (k_2 + 1 ) (app ((roman_output_list (number_pre))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) 64 )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < 64) ” 
  &&  “ (problem_156_spec number_pre out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) 64 )
).

Definition p156_int_to_mini_romank_partial_solve_wit_1_pure := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "o" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "h" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number_pre)
|--
  “ (64 > 0) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_1_aux := 
forall (number_pre: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (problem_156_pre number_pre )) ,
  TT && emp 
|--
  “ (64 > 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  emp
.

Definition p156_int_to_mini_romank_partial_solve_wit_1 := p156_int_to_mini_romank_partial_solve_wit_1_pure -> p156_int_to_mini_romank_partial_solve_wit_1_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_2 := 
forall (number_pre: Z) (retval: Z) (PreH1 : (number_pre = 1000)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= number_pre)) (PreH4 : (number_pre <= 1000)) (PreH5 : (problem_156_pre number_pre )) ,
  (CharArray.undef_full retval 64 )
|--
  “ (number_pre = 1000) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (problem_156_pre number_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (((number ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = k) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ”
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ”
).

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure_split_goal_4 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_pure_split_goal_5 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (((number ÷ 100 ) % ( 10 ) ) <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (((number ÷ 100 ) % ( 10 ) ) >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = 0)) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH21 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> ((number ÷ 100 ) % ( 10 ) ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_3_aux := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = 0)) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_thousand_list (number_pre)))) = k)) (PreH8 : (roman_thousand number_pre (roman_thousand_list (number_pre)) )) ,
  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (((number ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 109) ” 
  &&  “ (109 <= 127) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (100 <= 127) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = k) ” 
  &&  “ (((number_pre ÷ 100 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 100 ) % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (o = 0) ” 
  &&  “ ((Zlength ((roman_thousand_list (number_pre)))) = k) ” 
  &&  “ (roman_thousand number_pre (roman_thousand_list (number_pre)) ) ”
  &&  (CharArray.full out k (roman_thousand_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_3 := p156_int_to_mini_romank_partial_solve_wit_3_pure -> p156_int_to_mini_romank_partial_solve_wit_3_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (((number ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ ((Zlength ((roman_prefix1_list (number_pre)))) = k) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ”
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ”
).

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure_split_goal_4 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_pure_split_goal_5 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (o <= INT_MAX)) (PreH3 : (((number ÷ 10 ) % ( 10 ) ) <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (o >= INT_MIN)) (PreH9 : (((number ÷ 10 ) % ( 10 ) ) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = 0)) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH21 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> ((number ÷ 10 ) % ( 10 ) ))
  **  ((( &( "o" ) )) # Int  |-> o)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_4_aux := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = 0)) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix1_list (number_pre)))) = k)) (PreH8 : (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) )) ,
  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (((number ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 99) ” 
  &&  “ (99 <= 127) ” 
  &&  “ (0 <= 108) ” 
  &&  “ (108 <= 127) ” 
  &&  “ ((Zlength ((roman_prefix1_list (number_pre)))) = k) ” 
  &&  “ (((number_pre ÷ 10 ) % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= ((number_pre ÷ 10 ) % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (t = 0) ” 
  &&  “ (o = 0) ” 
  &&  “ ((Zlength ((roman_prefix1_list (number_pre)))) = k) ” 
  &&  “ (roman_prefix1 number_pre (roman_prefix1_list (number_pre)) ) ”
  &&  (CharArray.full out k (roman_prefix1_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_4 := p156_int_to_mini_romank_partial_solve_wit_4_pure -> p156_int_to_mini_romank_partial_solve_wit_4_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure := 
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= (number % ( 10 ) )) ” 
  &&  “ ((number % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((Zlength ((roman_prefix2_list (number_pre)))) = k) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ”
) \/
(
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ”
).

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure_split_goal_1 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((k + 4 ) < 64) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure_split_goal_2 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= (number_pre % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure_split_goal_3 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((number_pre % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure_split_goal_4 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ ((number_pre % ( 10 ) ) <= 9) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_pure_split_goal_5 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : ((number % ( 10 ) ) <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (h <= INT_MAX)) (PreH5 : (number <= INT_MAX)) (PreH6 : (number_pre <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : ((number % ( 10 ) ) >= INT_MIN)) (PreH9 : (t >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (number >= INT_MIN)) (PreH12 : (number_pre >= INT_MIN)) (PreH13 : (0 <= k)) (PreH14 : (1 <= number_pre)) (PreH15 : (number_pre <= 1000)) (PreH16 : (number = number_pre)) (PreH17 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH18 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH19 : (o = 0)) (PreH20 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH21 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  ((( &( "original" ) )) # Int  |-> number_pre)
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "o" ) )) # Int  |-> (number % ( 10 ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (0 <= (number_pre % ( 10 ) )) ”
.

Definition p156_int_to_mini_romank_partial_solve_wit_5_aux := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = 0)) (PreH7 : ((Zlength ((roman_prefix2_list (number_pre)))) = k)) (PreH8 : (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) )) ,
  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (64 <= INT_MAX) ” 
  &&  “ (0 <= (number % ( 10 ) )) ” 
  &&  “ ((number % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= 105) ” 
  &&  “ (105 <= 127) ” 
  &&  “ (0 <= 120) ” 
  &&  “ (120 <= 127) ” 
  &&  “ (0 <= 118) ” 
  &&  “ (118 <= 127) ” 
  &&  “ ((Zlength ((roman_prefix2_list (number_pre)))) = k) ” 
  &&  “ ((number_pre % ( 10 ) ) <= 9) ” 
  &&  “ (0 <= (number_pre % ( 10 ) )) ” 
  &&  “ ((k + 4 ) < 64) ” 
  &&  “ (0 <= k) ” 
  &&  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (t = ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (o = 0) ” 
  &&  “ ((Zlength ((roman_prefix2_list (number_pre)))) = k) ” 
  &&  “ (roman_prefix2 number_pre (roman_prefix2_list (number_pre)) ) ”
  &&  (CharArray.full out k (roman_prefix2_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
.

Definition p156_int_to_mini_romank_partial_solve_wit_5 := p156_int_to_mini_romank_partial_solve_wit_5_pure -> p156_int_to_mini_romank_partial_solve_wit_5_aux.

Definition p156_int_to_mini_romank_partial_solve_wit_6 := 
forall (number_pre: Z) (number: Z) (h: Z) (t: Z) (o: Z) (k: Z) (out: Z) (PreH1 : (1 <= number_pre)) (PreH2 : (number_pre <= 1000)) (PreH3 : (number = number_pre)) (PreH4 : (h = ((number ÷ 100 ) % ( 10 ) ))) (PreH5 : (t = ((number ÷ 10 ) % ( 10 ) ))) (PreH6 : (o = (number % ( 10 ) ))) (PreH7 : (0 <= k)) (PreH8 : (k < 64)) (PreH9 : ((Zlength ((roman_output_list (number_pre)))) = k)) (PreH10 : (roman_output number_pre (roman_output_list (number_pre)) )) ,
  (CharArray.full out k (roman_output_list (number_pre)) )
  **  (CharArray.undef_seg out k 64 )
|--
  “ (1 <= number_pre) ” 
  &&  “ (number_pre <= 1000) ” 
  &&  “ (number = number_pre) ” 
  &&  “ (h = ((number ÷ 100 ) % ( 10 ) )) ” 
  &&  “ (t = ((number ÷ 10 ) % ( 10 ) )) ” 
  &&  “ (o = (number % ( 10 ) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < 64) ” 
  &&  “ ((Zlength ((roman_output_list (number_pre)))) = k) ” 
  &&  “ (roman_output number_pre (roman_output_list (number_pre)) ) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k 64 )
  **  (CharArray.full out k (roman_output_list (number_pre)) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_append_roman_digit_safety_wit_1 : append_roman_digit_safety_wit_1.
Axiom proof_of_append_roman_digit_safety_wit_2 : append_roman_digit_safety_wit_2.
Axiom proof_of_append_roman_digit_safety_wit_3 : append_roman_digit_safety_wit_3.
Axiom proof_of_append_roman_digit_safety_wit_4 : append_roman_digit_safety_wit_4.
Axiom proof_of_append_roman_digit_safety_wit_5 : append_roman_digit_safety_wit_5.
Axiom proof_of_append_roman_digit_safety_wit_6 : append_roman_digit_safety_wit_6.
Axiom proof_of_append_roman_digit_safety_wit_7 : append_roman_digit_safety_wit_7.
Axiom proof_of_append_roman_digit_safety_wit_8 : append_roman_digit_safety_wit_8.
Axiom proof_of_append_roman_digit_safety_wit_9 : append_roman_digit_safety_wit_9.
Axiom proof_of_append_roman_digit_safety_wit_10 : append_roman_digit_safety_wit_10.
Axiom proof_of_append_roman_digit_safety_wit_11 : append_roman_digit_safety_wit_11.
Axiom proof_of_append_roman_digit_safety_wit_12 : append_roman_digit_safety_wit_12.
Axiom proof_of_append_roman_digit_safety_wit_13 : append_roman_digit_safety_wit_13.
Axiom proof_of_append_roman_digit_safety_wit_14 : append_roman_digit_safety_wit_14.
Axiom proof_of_append_roman_digit_safety_wit_15 : append_roman_digit_safety_wit_15.
Axiom proof_of_append_roman_digit_safety_wit_16 : append_roman_digit_safety_wit_16.
Axiom proof_of_append_roman_digit_safety_wit_17 : append_roman_digit_safety_wit_17.
Axiom proof_of_append_roman_digit_safety_wit_18 : append_roman_digit_safety_wit_18.
Axiom proof_of_append_roman_digit_safety_wit_19 : append_roman_digit_safety_wit_19.
Axiom proof_of_append_roman_digit_safety_wit_20 : append_roman_digit_safety_wit_20.
Axiom proof_of_append_roman_digit_safety_wit_21 : append_roman_digit_safety_wit_21.
Axiom proof_of_append_roman_digit_safety_wit_22 : append_roman_digit_safety_wit_22.
Axiom proof_of_append_roman_digit_safety_wit_23 : append_roman_digit_safety_wit_23.
Axiom proof_of_append_roman_digit_safety_wit_24 : append_roman_digit_safety_wit_24.
Axiom proof_of_append_roman_digit_safety_wit_25 : append_roman_digit_safety_wit_25.
Axiom proof_of_append_roman_digit_safety_wit_26 : append_roman_digit_safety_wit_26.
Axiom proof_of_append_roman_digit_safety_wit_27 : append_roman_digit_safety_wit_27.
Axiom proof_of_append_roman_digit_safety_wit_28 : append_roman_digit_safety_wit_28.
Axiom proof_of_append_roman_digit_safety_wit_29 : append_roman_digit_safety_wit_29.
Axiom proof_of_append_roman_digit_safety_wit_30 : append_roman_digit_safety_wit_30.
Axiom proof_of_append_roman_digit_safety_wit_31 : append_roman_digit_safety_wit_31.
Axiom proof_of_append_roman_digit_safety_wit_32 : append_roman_digit_safety_wit_32.
Axiom proof_of_append_roman_digit_safety_wit_33 : append_roman_digit_safety_wit_33.
Axiom proof_of_append_roman_digit_safety_wit_34 : append_roman_digit_safety_wit_34.
Axiom proof_of_append_roman_digit_safety_wit_35 : append_roman_digit_safety_wit_35.
Axiom proof_of_append_roman_digit_safety_wit_36 : append_roman_digit_safety_wit_36.
Axiom proof_of_append_roman_digit_safety_wit_37 : append_roman_digit_safety_wit_37.
Axiom proof_of_append_roman_digit_safety_wit_38 : append_roman_digit_safety_wit_38.
Axiom proof_of_append_roman_digit_safety_wit_39 : append_roman_digit_safety_wit_39.
Axiom proof_of_append_roman_digit_safety_wit_40 : append_roman_digit_safety_wit_40.
Axiom proof_of_append_roman_digit_safety_wit_41 : append_roman_digit_safety_wit_41.
Axiom proof_of_append_roman_digit_safety_wit_42 : append_roman_digit_safety_wit_42.
Axiom proof_of_append_roman_digit_safety_wit_43 : append_roman_digit_safety_wit_43.
Axiom proof_of_append_roman_digit_safety_wit_44 : append_roman_digit_safety_wit_44.
Axiom proof_of_append_roman_digit_safety_wit_45 : append_roman_digit_safety_wit_45.
Axiom proof_of_append_roman_digit_safety_wit_46 : append_roman_digit_safety_wit_46.
Axiom proof_of_append_roman_digit_safety_wit_47 : append_roman_digit_safety_wit_47.
Axiom proof_of_append_roman_digit_safety_wit_48 : append_roman_digit_safety_wit_48.
Axiom proof_of_append_roman_digit_safety_wit_49 : append_roman_digit_safety_wit_49.
Axiom proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Axiom proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Axiom proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Axiom proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Axiom proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Axiom proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Axiom proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Axiom proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Axiom proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Axiom proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Axiom proof_of_append_roman_digit_partial_solve_wit_1 : append_roman_digit_partial_solve_wit_1.
Axiom proof_of_append_roman_digit_partial_solve_wit_2 : append_roman_digit_partial_solve_wit_2.
Axiom proof_of_append_roman_digit_partial_solve_wit_3 : append_roman_digit_partial_solve_wit_3.
Axiom proof_of_append_roman_digit_partial_solve_wit_4 : append_roman_digit_partial_solve_wit_4.
Axiom proof_of_append_roman_digit_partial_solve_wit_5 : append_roman_digit_partial_solve_wit_5.
Axiom proof_of_append_roman_digit_partial_solve_wit_6 : append_roman_digit_partial_solve_wit_6.
Axiom proof_of_append_roman_digit_partial_solve_wit_7 : append_roman_digit_partial_solve_wit_7.
Axiom proof_of_append_roman_digit_partial_solve_wit_8 : append_roman_digit_partial_solve_wit_8.
Axiom proof_of_append_roman_digit_partial_solve_wit_9 : append_roman_digit_partial_solve_wit_9.
Axiom proof_of_append_roman_digit_partial_solve_wit_10 : append_roman_digit_partial_solve_wit_10.
Axiom proof_of_append_roman_digit_partial_solve_wit_11 : append_roman_digit_partial_solve_wit_11.
Axiom proof_of_append_roman_digit_partial_solve_wit_12 : append_roman_digit_partial_solve_wit_12.
Axiom proof_of_append_roman_digit_partial_solve_wit_13 : append_roman_digit_partial_solve_wit_13.
Axiom proof_of_append_roman_digit_partial_solve_wit_14 : append_roman_digit_partial_solve_wit_14.
Axiom proof_of_append_roman_digit_partial_solve_wit_15 : append_roman_digit_partial_solve_wit_15.
Axiom proof_of_append_roman_digit_partial_solve_wit_16 : append_roman_digit_partial_solve_wit_16.
Axiom proof_of_append_roman_digit_partial_solve_wit_17 : append_roman_digit_partial_solve_wit_17.
Axiom proof_of_append_roman_digit_partial_solve_wit_18 : append_roman_digit_partial_solve_wit_18.
Axiom proof_of_append_roman_digit_partial_solve_wit_19 : append_roman_digit_partial_solve_wit_19.
Axiom proof_of_append_roman_digit_partial_solve_wit_20 : append_roman_digit_partial_solve_wit_20.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_1 : p156_int_to_mini_romank_safety_wit_1.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_2 : p156_int_to_mini_romank_safety_wit_2.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_3 : p156_int_to_mini_romank_safety_wit_3.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_4 : p156_int_to_mini_romank_safety_wit_4.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_5 : p156_int_to_mini_romank_safety_wit_5.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_6 : p156_int_to_mini_romank_safety_wit_6.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_7 : p156_int_to_mini_romank_safety_wit_7.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_8 : p156_int_to_mini_romank_safety_wit_8.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_9 : p156_int_to_mini_romank_safety_wit_9.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_10 : p156_int_to_mini_romank_safety_wit_10.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_11 : p156_int_to_mini_romank_safety_wit_11.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_12 : p156_int_to_mini_romank_safety_wit_12.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_13 : p156_int_to_mini_romank_safety_wit_13.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_14 : p156_int_to_mini_romank_safety_wit_14.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_15 : p156_int_to_mini_romank_safety_wit_15.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_16 : p156_int_to_mini_romank_safety_wit_16.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_17 : p156_int_to_mini_romank_safety_wit_17.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_18 : p156_int_to_mini_romank_safety_wit_18.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_19 : p156_int_to_mini_romank_safety_wit_19.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_20 : p156_int_to_mini_romank_safety_wit_20.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_21 : p156_int_to_mini_romank_safety_wit_21.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_22 : p156_int_to_mini_romank_safety_wit_22.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_23 : p156_int_to_mini_romank_safety_wit_23.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_24 : p156_int_to_mini_romank_safety_wit_24.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_25 : p156_int_to_mini_romank_safety_wit_25.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_26 : p156_int_to_mini_romank_safety_wit_26.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_27 : p156_int_to_mini_romank_safety_wit_27.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_28 : p156_int_to_mini_romank_safety_wit_28.
Axiom proof_of_p156_int_to_mini_romank_safety_wit_29 : p156_int_to_mini_romank_safety_wit_29.
Axiom proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Axiom proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Axiom proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Axiom proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Axiom proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Axiom proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_1_pure : p156_int_to_mini_romank_partial_solve_wit_1_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_1 : p156_int_to_mini_romank_partial_solve_wit_1.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_2 : p156_int_to_mini_romank_partial_solve_wit_2.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_3 : p156_int_to_mini_romank_partial_solve_wit_3.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_4 : p156_int_to_mini_romank_partial_solve_wit_4.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_5 : p156_int_to_mini_romank_partial_solve_wit_5.
Axiom proof_of_p156_int_to_mini_romank_partial_solve_wit_6 : p156_int_to_mini_romank_partial_solve_wit_6.

End VC_Correct.
