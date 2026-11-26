Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Fixpoint contains_zb_125 (xs : list Z) (x : Z) : bool :=
  match xs with
  | nil => false
  | y :: ys => if Z.eqb x y then true else contains_zb_125 ys x
  end.

Definition contains_z_125 (xs : list Z) (x : Z) : Prop :=
  contains_zb_125 xs x = true.

Definition c_string (xs : list Z) : list Z := xs ++ 0 :: nil.

Definition zslice (xs : list Z) (lo hi : Z) : list Z :=
  firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) xs).

Definition word_payload_125 (xs : list Z) (lo hi : Z) : list Z :=
  zslice xs lo hi.

Definition word_row_125 (xs : list Z) (lo hi : Z) : list Z :=
  word_payload_125 xs lo hi.

Definition split_scan_current_125 (xs : list Z) (i sep : Z) : list Z :=
  nil.

Definition valid_split_words_input_125 (_ : list Z) : Prop := True.

Definition problem_125_pre_z (_ : list Z) : Prop := True.

Definition problem_125_spec_z (_ : list Z) (_ : list (list Z)) : Prop := True.

Definition split_scan_state_125
  (_ : list Z) (_ _ _ : Z) (_ : list (list Z)) : Prop := True.

Definition strchr_result (_ : list Z) (_ _ _ : Z) : Prop := True.

Definition decimal_write_state_125
  (_ _ _ _ : Z) (_ : list Z) : Prop := True.

Definition split_words_rows_heap_125
  (_ : list Z) (_ : list (list Z)) : Assertion := emp.

Fixpoint split_on_sep_acc
  (sep : Z) (xs cur : list Z) (acc : list (list Z)) : list (list Z) :=
  match xs with
  | nil =>
      match cur with
      | nil => rev acc
      | _ => rev (rev cur :: acc)
      end
  | x :: xt =>
      if Z.eqb x sep then
        match cur with
        | nil => split_on_sep_acc sep xt nil acc
        | _ => split_on_sep_acc sep xt nil (rev cur :: acc)
        end
      else split_on_sep_acc sep xt (x :: cur) acc
  end.

Definition split_output_rows_125 (xs : list Z) (sep : Z) : list (list Z) :=
  split_on_sep_acc sep xs nil nil.

Definition odd_lower_char_125 (x : Z) : Z :=
  if andb (andb (Z.leb 97 x) (Z.leb x 122)) (Z.even x) then 1 else 0.

Definition odd_lower_prefix_125 (xs : list Z) (i : Z) : Z :=
  fold_left Z.add (map odd_lower_char_125 (firstn (Z.to_nat i) xs)) 0.

Definition odd_lower_count_125 (xs : list Z) : Z :=
  odd_lower_prefix_125 xs (Zlength xs).
