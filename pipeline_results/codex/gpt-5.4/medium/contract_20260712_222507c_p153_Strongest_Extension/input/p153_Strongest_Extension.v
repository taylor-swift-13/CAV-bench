Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.

Import ListNotations.

Local Open Scope Z_scope.

Definition dot_char : Z := 46.

Definition is_uppercase_ascii (ch : Z) : bool :=
  Z.leb 65 ch && Z.leb ch 90.

Definition is_lowercase_ascii (ch : Z) : bool :=
  Z.leb 97 ch && Z.leb ch 122.

Fixpoint uppercase_count (s : list Z) : Z :=
  match s with
  | [] => 0
  | ch :: rest =>
      (if is_uppercase_ascii ch then 1 else 0) + uppercase_count rest
  end.

Fixpoint lowercase_count (s : list Z) : Z :=
  match s with
  | [] => 0
  | ch :: rest =>
      (if is_lowercase_ascii ch then 1 else 0) + lowercase_count rest
  end.

Definition extension_strength (s : list Z) : Z :=
  uppercase_count s - lowercase_count s.

Definition nth_extension (i : Z) (exts : list (list Z)) : list Z :=
  nth (Z.to_nat i) exts [].

Definition StrongestExtensionIndex
    (exts : list (list Z)) (n idx : Z) : Prop :=
  0 <= idx < n /\
  forall k,
    0 <= k < n ->
    extension_strength (nth_extension k exts) <=
      extension_strength (nth_extension idx exts) /\
    (extension_strength (nth_extension k exts) =
       extension_strength (nth_extension idx exts) ->
     idx <= k).

Definition strongest_extension_output
    (class_name ext : list Z) : list Z :=
  class_name ++ dot_char :: ext.

Definition StrongestExtensionResult
    (class_name : list Z)
    (exts : list (list Z))
    (n : Z)
    (out : list Z) : Prop :=
  exists idx,
    StrongestExtensionIndex exts n idx /\
    out = strongest_extension_output class_name (nth_extension idx exts).
