From Coq Require Import ZArith Floats.Floats Uint63.

Open Scope Z_scope.

Definition fp32 := float.

Definition int_max_z : Z := 2147483647.

Definition trunc_nonneg_finite (m : positive) (e : Z) : Z :=
  if Z.geb e 0 then Z.pos m * 2 ^ e else Z.shiftr (Z.pos m) (- e).

Definition trunc_to_int_z (x : fp32) : option Z :=
  match Prim2SF x with
  | S754_zero false => Some 0
  | S754_finite false m e => Some (trunc_nonneg_finite m e)
  | _ => None
  end.

Definition truncate_number_pre (x : fp32) : Prop :=
  match trunc_to_int_z x with
  | Some z => z < int_max_z
  | None => False
  end.

Definition truncate_number_spec (x y : fp32) : Prop :=
  match trunc_to_int_z x with
  | Some z =>
      z < int_max_z /\
      y = PrimFloat.sub x (of_uint63 (Uint63.of_Z z))
  | None => False
  end.
