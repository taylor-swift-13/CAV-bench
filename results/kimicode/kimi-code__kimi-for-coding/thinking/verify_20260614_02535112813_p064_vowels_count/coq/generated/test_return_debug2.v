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
From SimpleC.EE.CAV.verify_20260614_02535112813_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma Znth_app_l :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    Znth i (l ++ 0 :: nil) 0 = Znth i l 0.
Proof.
  intros l i Hi.
  rewrite app_Znth1; try auto; try lia.
Qed.

Lemma count_regular_vowels_upto_len :
  forall (l : list Z), count_regular_vowels_upto (Zlength l) l = count_regular_vowels_list l.
Admitted.

Ltac dbg_return_y :=
  pre_process;
  split_pure_spatial;
  [ cancel
  | split_pures;
    [ assumption
    | match goal with
      | Hc : ?c = count_regular_vowels_upto ?i ?l,
        Hlen : Zlength ?l = ?len,
        Hge : ?i >= ?len,
        Hle : ?i <= ?len,
        Hy : Znth (?len - 1) (?l ++ 0 :: nil) 0 = _ |- _ =>
          assert (Hi : i = len) by lia;
          rewrite Hi in Hc;
          unfold problem_64_spec;
          rewrite Hc;
          rewrite <- Hlen;
          rewrite count_regular_vowels_upto_len;
          rewrite Hlen in Hy;
          rewrite Znth_app_l in Hy by lia;
          let T := type of Hy in idtac "Hy type:" T;
          apply last_y_add_y; [lia | first [left; exact Hy | right; exact Hy] ]
      end ] ].

Lemma test : p064_vowels_count_return_wit_1.
Proof. dbg_return_y. Admitted.
