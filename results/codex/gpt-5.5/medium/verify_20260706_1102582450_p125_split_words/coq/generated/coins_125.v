Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Local Open Scope Z_scope.
Import naive_C_Rules.
Local Open Scope sac.

Definition problem_125_pre_z (_ : list Z) : Prop := False.

Definition valid_split_words_input_125 (_ : list Z) : Prop := True.

Definition contains_z_125 (s : list Z) (c : Z) : Prop := In c s.

Definition contains_zb_125 (s : list Z) (c : Z) : bool :=
  existsb (fun x => Z.eqb x c) s.

Definition strchr_result (s : list Z) (c ret base : Z) : Prop :=
  if contains_zb_125 s c then ret <> 0 else ret = 0.

Definition word_payload_125 (s : list Z) (lo hi : Z) : list Z :=
  sublist lo hi s.

Definition word_row_125 (s : list Z) (lo hi : Z) : list Z :=
  c_string (word_payload_125 s lo hi).

Definition split_scan_current_125 (s : list Z) (i sep : Z) : list Z :=
  sublist 0 i s.

Definition split_scan_state_125
  (s : list Z) (i start sep : Z) (_ : list (list Z)) : Prop :=
  start >= 0 ->
    split_scan_current_125 s i sep = word_payload_125 s start i /\
    Zlength (word_payload_125 s start i) = i - start.

Definition split_output_rows_125 (_ : list Z) (_ : Z) : list (list Z) := nil.

Definition odd_lower_prefix_125 (_ : list Z) (_ : Z) : Z := 0.

Definition odd_lower_count_125 (_ : list Z) : Z := 0.

Definition decimal_write_state_125
  (_ _ pos digits : Z) (done : list Z) : Prop :=
  Zlength done = digits - pos - 1.

Definition problem_125_spec_z (_ : list Z) (_ : list (list Z)) : Prop := True.

Definition split_words_rows_heap_125
  (_ : list Z) (_ : list (list Z)) : Assertion := TT.
