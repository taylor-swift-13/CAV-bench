Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Open Scope Z_scope.

Definition byte_space : Z := 32.

Definition digit_word (d : Z) : list Z :=
  match d with
  | 0 => [122; 101; 114; 111]
  | 1 => [111; 110; 101]
  | 2 => [116; 119; 111]
  | 3 => [116; 104; 114; 101; 101]
  | 4 => [102; 111; 117; 114]
  | 5 => [102; 105; 118; 101]
  | 6 => [115; 105; 120]
  | 7 => [115; 101; 118; 101; 110]
  | 8 => [101; 105; 103; 104; 116]
  | _ => [110; 105; 110; 101]
  end.

Definition digit_in_range (d : Z) : Prop :=
  0 <= d <= 9.

Definition digits_in_range (ds : list Z) : Prop :=
  Forall digit_in_range ds.

Fixpoint render_digits (ds : list Z) : list Z :=
  match ds with
  | [] => []
  | d :: ds' =>
      match ds' with
      | [] => digit_word d
      | _ => digit_word d ++ byte_space :: render_digits ds'
      end
  end.

Fixpoint nondecreasing_from (prev : Z) (ds : list Z) : Prop :=
  match ds with
  | [] => True
  | x :: tl => prev <= x /\ nondecreasing_from x tl
  end.

Definition nondecreasing_digits (ds : list Z) : Prop :=
  match ds with
  | [] => True
  | x :: tl => nondecreasing_from x tl
  end.

Fixpoint count_digit (d : Z) (ds : list Z) : Z :=
  match ds with
  | [] => 0
  | x :: xs => (if Z.eqb x d then 1 else 0) + count_digit d xs
  end.

Definition same_digit_counts (ds1 ds2 : list Z) : Prop :=
  forall d, 0 <= d <= 9 -> count_digit d ds1 = count_digit d ds2.

Definition problem_19_input (input digits : list Z) : Prop :=
  digits_in_range digits /\
  input = render_digits digits.

Definition problem_19_output (input output : list Z) : Prop :=
  exists digits_in digits_out,
    problem_19_input input digits_in /\
    digits_in_range digits_out /\
    nondecreasing_digits digits_out /\
    same_digit_counts digits_in digits_out /\
    output = render_digits digits_out.
