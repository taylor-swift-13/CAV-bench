Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Local Open Scope sac.

Module F32Array.
Definition full (p n : Z) (l : list Z) : Assertion :=
  FloatArray.full p n (map fp32_of_bits l).

Definition missing_i (p i x y : Z) (l : list Z) : Assertion :=
  FloatArray.missing_i p i x y (map fp32_of_bits l).

Definition seg (p x y : Z) (l : list Z) : Assertion :=
  FloatArray.seg p x y (map fp32_of_bits l).

Definition seg_shape (p x y : Z) : Assertion :=
  FloatArray.seg_shape p x y.

Definition full_shape (p n : Z) : Assertion :=
  FloatArray.full_shape p n.

Definition missing_i_shape (p i x y : Z) : Assertion :=
  FloatArray.missing_i_shape p i x y.

Definition undef_full (p n : Z) : Assertion :=
  FloatArray.undef_full p n.

Definition undef_seg (p x y : Z) : Assertion :=
  FloatArray.undef_seg p x y.

Definition undef_missing_i (p i x y : Z) : Assertion :=
  FloatArray.undef_missing_i p i x y.
End F32Array.

Definition pair_sorted (x y : fp32) : Prop :=
  fp32_le x y.

Definition pair_sorted_bits (x y : Z) : Prop :=
  pair_sorted (fp32_of_bits x) (fp32_of_bits y).
