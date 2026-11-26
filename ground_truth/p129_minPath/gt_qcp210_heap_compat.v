Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Require Import Coq.Lists.List.
Import ListNotations.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import int_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Ltac gt_native_enter_vc := try match goal with |- _ \/ _ => left; intros end.

Ltac gt_close_small_array :=
  first [
    match goal with |- _ |-- IntArray.seg _ _ _ [_] =>
      rewrite IntArray.seg_unfold;
      rewrite IntArray.seg_empty;
      cbn [StoreIntAsElement.storeA];
      entailer_with ltac:(lia || nia || int_auto)
    end
  | match goal with |- _ |-- CharArray.full _ 1 [_] =>
      rewrite CharArray.full_unfold;
      rewrite CharArray.seg_empty;
      cbn [StoreCharAsElement.storeA];
      entailer_with ltac:(lia || nia || int_auto)
    end ].

Tactic Notation "entailer!" :=
  gt_native_enter_vc;
  repeat rewrite CharArray.undef_seg_empty;
  repeat rewrite IntArray.undef_seg_empty;
  repeat rewrite PtrArray.undef_seg_empty;
  entailer_with ltac:(lia || nia || int_auto);
  try solve [gt_close_small_array].

Tactic Notation "Intros" :=
  gt_native_enter_vc;
  set_String_name; pureIntros; subst_all_strings.
