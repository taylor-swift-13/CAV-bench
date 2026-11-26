From Coq Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

Definition int_min : Z := -2147483648.
Definition int_max : Z := 2147483647.

Definition int_range (x : Z) : Prop :=
  int_min <= x <= int_max.

Definition int_rangeb (x : Z) : bool :=
  Z.leb int_min x && Z.leb x int_max.

Fixpoint zpow_nat (base : Z) (exp : nat) : Z :=
  match exp with
  | O => 1
  | S exp' => base * zpow_nat base exp'
  end.

Fixpoint listZ_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Z.eqb x y && listZ_eqb xs' ys'
  | _, _ => false
  end.

Fixpoint strcmp_value (s1 s2 : list Z) : Z :=
  match s1, s2 with
  | [], [] => 0
  | [], y :: _ => 0 - y
  | x :: _, [] => x
  | x :: s1', y :: s2' =>
      if Z.eqb x y then strcmp_value s1' s2' else x - y
  end.

Definition he_strcmp_spec (s1 s2 : list Z) (ret : Z) : Prop :=
  ret = strcmp_value s1 s2.

Definition plus_row : list Z := [43; 0].
Definition minus_row : list Z := [45; 0].
Definition mul_row : list Z := [42; 0].
Definition div_row : list Z := [47; 47; 0].
Definition pow_row : list Z := [42; 42; 0].

Definition is_plus_row (row : list Z) : bool := listZ_eqb row plus_row.
Definition is_minus_row (row : list Z) : bool := listZ_eqb row minus_row.
Definition is_mul_row (row : list Z) : bool := listZ_eqb row mul_row.
Definition is_div_row (row : list Z) : bool := listZ_eqb row div_row.
Definition is_pow_row (row : list Z) : bool := listZ_eqb row pow_row.

Definition checked_add (x y : Z) : option Z :=
  let r := x + y in
  if int_rangeb r then Some r else None.

Definition checked_sub (x y : Z) : option Z :=
  let r := x - y in
  if int_rangeb r then Some r else None.

Definition checked_mul (x y : Z) : option Z :=
  let r := x * y in
  if int_rangeb r then Some r else None.

Definition checked_div (x y : Z) : option Z :=
  if Z.eqb y 0 then None
  else
    let r := Z.div x y in
    if int_rangeb r then Some r else None.

Definition checked_pow (x y : Z) : option Z :=
  if 0 <=? y then
    let r := zpow_nat x (Z.to_nat y) in
    if int_rangeb r then Some r else None
  else None.

Fixpoint eval_power_chain_fuel (fuel : nat) (acc : Z)
         (ops : list (list Z)) (nums : list Z)
  : option (Z * list (list Z) * list Z) :=
  match fuel with
  | O => None
  | S fuel' =>
      match ops, nums with
      | op :: ops', n :: nums' =>
          if is_pow_row op then
            match checked_pow acc n with
            | Some acc' => eval_power_chain_fuel fuel' acc' ops' nums'
            | None => None
            end
          else Some (acc, ops, nums)
      | _, _ => Some (acc, ops, nums)
      end
  end.

Fixpoint eval_term_fuel (fuel : nat) (acc : Z)
         (ops : list (list Z)) (nums : list Z)
  : option (Z * list (list Z) * list Z) :=
  match fuel with
  | O => None
  | S fuel' =>
      match ops with
      | [] => Some (acc, [], nums)
      | op :: ops' =>
          if (is_mul_row op || is_div_row op)%bool then
            match nums with
            | [] => None
            | n :: nums' =>
                match eval_power_chain_fuel fuel' n ops' nums' with
                | Some (rhs, ops'', nums'') =>
                    match
                      if is_mul_row op then checked_mul acc rhs
                      else checked_div acc rhs
                    with
                    | Some acc' => eval_term_fuel fuel' acc' ops'' nums''
                    | None => None
                    end
                | None => None
                end
            end
          else Some (acc, ops, nums)
      end
  end.

Fixpoint eval_expr_fuel (fuel : nat) (sum_acc term_acc : Z)
         (pending_plus : bool) (ops : list (list Z)) (nums : list Z)
  : option Z :=
  match fuel with
  | O => None
  | S fuel' =>
      match ops with
      | [] =>
          if pending_plus then checked_add sum_acc term_acc
          else checked_sub sum_acc term_acc
      | op :: ops' =>
          if (is_plus_row op || is_minus_row op)%bool then
            match
              if pending_plus then checked_add sum_acc term_acc
              else checked_sub sum_acc term_acc
            with
            | None => None
            | Some sum_acc' =>
                match nums with
                | [] => None
                | n :: nums' =>
                    match eval_power_chain_fuel fuel' n ops' nums' with
                    | Some (next_factor, ops'', nums'') =>
                        match eval_term_fuel fuel' next_factor ops'' nums'' with
                        | Some (next_term, ops''', nums''') =>
                            eval_expr_fuel fuel' sum_acc' next_term
                              (is_plus_row op) ops''' nums'''
                        | None => None
                        end
                    | None => None
                    end
                end
            end
          else None
      end
  end.

Definition do_algebra_eval (ops : list (list Z)) (nums : list Z) : option Z :=
  match nums with
  | [] => None
  | n :: nums' =>
      let fuel := S (length ops + length nums') in
      match eval_power_chain_fuel fuel n ops nums' with
      | Some (first_factor, ops', nums'') =>
          match eval_term_fuel fuel first_factor ops' nums'' with
          | Some (first_term, ops'', nums''') =>
              eval_expr_fuel fuel 0 first_term true ops'' nums'''
          | None => None
          end
      | None => None
      end
  end.

Definition do_algebra_defined (ops : list (list Z)) (nums : list Z) : Prop :=
  exists ret, do_algebra_eval ops nums = Some ret.

Definition do_algebra_result (ops : list (list Z)) (nums : list Z) (ret : Z) : Prop :=
  do_algebra_eval ops nums = Some ret.
