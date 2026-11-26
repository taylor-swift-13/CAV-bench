Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260621_17485116445_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p093_encode.
Require Import string_bridge.
Local Open Scope sac.

(* Helper lemmas *)

Lemma p093_Zlength_l : forall (len: Z) (l: list Z) (message: Z),
  CharArray.full message (len + 1) (app l (cons 0 nil)) |-- “ Zlength l = len ”.
Proof.
  intros.
  prop_apply (CharArray.full_Zlength message (len + 1) (app l (cons 0 nil))).
  Intros.
  rewrite Zlength_app in H.
  rewrite Zlength_cons in H.
  rewrite Zlength_nil in H.
  entailer!.
Qed.

Lemma p093_Znth_app_l : forall (i: Z) (l: list Z),
  0 <= i -> i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros. unfold Znth.
  assert (Z.to_nat i < length l)%nat by (rewrite Zlength_correct in H0; lia).
  rewrite app_nth1; auto; reflexivity.
Qed.

Lemma p093_Znth_app_last : forall (i: Z) (l: list Z) (e d: Z),
  i = Zlength l -> Znth i (app l (cons e nil)) d = e.
Proof.
  intros. unfold Znth. subst.
  replace (Z.to_nat (Zlength l)) with (length l) by (rewrite Zlength_correct; lia).
  rewrite app_nth2; [|auto with arith].
  replace (length l - length l)%nat with 0%nat by lia.
  simpl. reflexivity.
Qed.

Lemma p093_Znth_cons_0 : forall (x: Z) (l: list Z) (d: Z),
  Znth 0 (cons x l) d = x.
Proof.
  intros. unfold Znth. simpl. reflexivity.
Qed.

Lemma p093_is_vowel_false : forall c,
  c <> 65 -> c <> 69 -> c <> 73 -> c <> 79 -> c <> 85 ->
  c <> 97 -> c <> 101 -> c <> 105 -> c <> 111 -> c <> 117 ->
  is_vowel c = false.
Proof.
  intros. unfold is_vowel.
  repeat match goal with
    | H: ?x <> ?y |- context [Z.eqb ?x ?y] =>
        rewrite (proj2 (Z.eqb_neq x y) H)
    end.
  reflexivity.
Qed.

Lemma p093_encode_char_lowercase : forall c,
  97 <= c <= 122 ->
  encode_char c = if is_vowel (c - 32) then c - 32 + 2 else c - 32.
Proof.
  intros. unfold encode_char, swap_case.
  case_eq (Z.leb 97 c); intros; try lia.
  case_eq (Z.leb c 122); intros; try lia.
  simpl. reflexivity.
Qed.

Lemma p093_encode_char_uppercase : forall c,
  65 <= c <= 90 ->
  encode_char c = if is_vowel (c + 32) then c + 32 + 2 else c + 32.
Proof.
  intros. unfold encode_char, swap_case.
  case_eq (Z.leb 97 c); intros; try lia.
  case_eq (Z.leb c 122); intros; try lia.
  simpl.
  case_eq (Z.leb 65 c); intros; try lia.
  case_eq (Z.leb c 90); intros; try lia.
  simpl. reflexivity.
Qed.

Lemma p093_encode_char_nonletter : forall c,
  (c < 65 \/ c > 90) -> (c < 97 \/ c > 122) ->
  encode_char c = c.
Proof.
  intros. unfold encode_char, swap_case.
  destruct (Z.leb_spec 97 c); destruct (Z.leb_spec c 122); try lia;
  destruct (Z.leb_spec 65 c); destruct (Z.leb_spec c 90); try lia.
  all: cbn; assert (is_vowel c = false) by (apply p093_is_vowel_false; intros; lia);
       rewrite H5; reflexivity.
Qed.

Lemma p093_signed_last_nbits_id : forall c,
  0 <= c < 128 -> signed_last_nbits c 8 = c.
Proof.
  intros. apply signed_last_nbits_eq; lia.
Qed.

Lemma proof_of_p093_encode_safety_wit_1 : p093_encode_safety_wit_1.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_2 : p093_encode_safety_wit_2.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_3 : p093_encode_safety_wit_3.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_4 : p093_encode_safety_wit_4.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_5 : p093_encode_safety_wit_5.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_6 : p093_encode_safety_wit_6.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_7 : p093_encode_safety_wit_7.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_8 : p093_encode_safety_wit_8.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_9 : p093_encode_safety_wit_9.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_10 : p093_encode_safety_wit_10.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_11 : p093_encode_safety_wit_11.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_12 : p093_encode_safety_wit_12.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_13 : p093_encode_safety_wit_13.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_14 : p093_encode_safety_wit_14.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_15 : p093_encode_safety_wit_15.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_16 : p093_encode_safety_wit_16.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_17 : p093_encode_safety_wit_17.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_18 : p093_encode_safety_wit_18.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_19 : p093_encode_safety_wit_19.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_20 : p093_encode_safety_wit_20.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_21 : p093_encode_safety_wit_21.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_22 : p093_encode_safety_wit_22.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_23 : p093_encode_safety_wit_23.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_24 : p093_encode_safety_wit_24.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_25 : p093_encode_safety_wit_25.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_26 : p093_encode_safety_wit_26.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_27 : p093_encode_safety_wit_27.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_28 : p093_encode_safety_wit_28.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_29 : p093_encode_safety_wit_29.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_30 : p093_encode_safety_wit_30.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_31 : p093_encode_safety_wit_31.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_32 : p093_encode_safety_wit_32.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_33 : p093_encode_safety_wit_33.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_34 : p093_encode_safety_wit_34.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_35 : p093_encode_safety_wit_35.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_36 : p093_encode_safety_wit_36.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_37 : p093_encode_safety_wit_37.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_38 : p093_encode_safety_wit_38.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_39 : p093_encode_safety_wit_39.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_40 : p093_encode_safety_wit_40.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_41 : p093_encode_safety_wit_41.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_42 : p093_encode_safety_wit_42.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_43 : p093_encode_safety_wit_43.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_44 : p093_encode_safety_wit_44.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_45 : p093_encode_safety_wit_45.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_46 : p093_encode_safety_wit_46.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_47 : p093_encode_safety_wit_47.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_48 : p093_encode_safety_wit_48.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_49 : p093_encode_safety_wit_49.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_50 : p093_encode_safety_wit_50.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_51 : p093_encode_safety_wit_51.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_52 : p093_encode_safety_wit_52.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_53 : p093_encode_safety_wit_53.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_54 : p093_encode_safety_wit_54.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_55 : p093_encode_safety_wit_55.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_56 : p093_encode_safety_wit_56.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_57 : p093_encode_safety_wit_57.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_58 : p093_encode_safety_wit_58.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_59 : p093_encode_safety_wit_59.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_60 : p093_encode_safety_wit_60.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_61 : p093_encode_safety_wit_61.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_62 : p093_encode_safety_wit_62.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_63 : p093_encode_safety_wit_63.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_64 : p093_encode_safety_wit_64.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_65 : p093_encode_safety_wit_65.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_66 : p093_encode_safety_wit_66.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_67 : p093_encode_safety_wit_67.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_68 : p093_encode_safety_wit_68.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_69 : p093_encode_safety_wit_69.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_70 : p093_encode_safety_wit_70.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_71 : p093_encode_safety_wit_71.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_72 : p093_encode_safety_wit_72.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_73 : p093_encode_safety_wit_73.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_74 : p093_encode_safety_wit_74.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_75 : p093_encode_safety_wit_75.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_76 : p093_encode_safety_wit_76.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_77 : p093_encode_safety_wit_77.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_78 : p093_encode_safety_wit_78.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_79 : p093_encode_safety_wit_79.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_80 : p093_encode_safety_wit_80.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_81 : p093_encode_safety_wit_81.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_82 : p093_encode_safety_wit_82.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_83 : p093_encode_safety_wit_83.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_84 : p093_encode_safety_wit_84.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_85 : p093_encode_safety_wit_85.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_86 : p093_encode_safety_wit_86.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_87 : p093_encode_safety_wit_87.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_88 : p093_encode_safety_wit_88.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_89 : p093_encode_safety_wit_89.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_90 : p093_encode_safety_wit_90.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_91 : p093_encode_safety_wit_91.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_92 : p093_encode_safety_wit_92.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_93 : p093_encode_safety_wit_93.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_94 : p093_encode_safety_wit_94.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_95 : p093_encode_safety_wit_95.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_96 : p093_encode_safety_wit_96.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_97 : p093_encode_safety_wit_97.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_98 : p093_encode_safety_wit_98.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_99 : p093_encode_safety_wit_99.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_100 : p093_encode_safety_wit_100.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_101 : p093_encode_safety_wit_101.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_102 : p093_encode_safety_wit_102.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_103 : p093_encode_safety_wit_103.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_104 : p093_encode_safety_wit_104.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_105 : p093_encode_safety_wit_105.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_106 : p093_encode_safety_wit_106.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_107 : p093_encode_safety_wit_107.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_108 : p093_encode_safety_wit_108.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_109 : p093_encode_safety_wit_109.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_110 : p093_encode_safety_wit_110.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_111 : p093_encode_safety_wit_111.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_112 : p093_encode_safety_wit_112.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_113 : p093_encode_safety_wit_113.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_114 : p093_encode_safety_wit_114.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_115 : p093_encode_safety_wit_115.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_116 : p093_encode_safety_wit_116.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_117 : p093_encode_safety_wit_117.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_118 : p093_encode_safety_wit_118.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_119 : p093_encode_safety_wit_119.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_120 : p093_encode_safety_wit_120.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_121 : p093_encode_safety_wit_121.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_122 : p093_encode_safety_wit_122.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_123 : p093_encode_safety_wit_123.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_124 : p093_encode_safety_wit_124.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_125 : p093_encode_safety_wit_125.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_126 : p093_encode_safety_wit_126.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_127 : p093_encode_safety_wit_127.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_128 : p093_encode_safety_wit_128.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_129 : p093_encode_safety_wit_129.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_130 : p093_encode_safety_wit_130.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_131 : p093_encode_safety_wit_131.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_132 : p093_encode_safety_wit_132.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_133 : p093_encode_safety_wit_133.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_134 : p093_encode_safety_wit_134.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_135 : p093_encode_safety_wit_135.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_136 : p093_encode_safety_wit_136.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_137 : p093_encode_safety_wit_137.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_138 : p093_encode_safety_wit_138.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_139 : p093_encode_safety_wit_139.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_140 : p093_encode_safety_wit_140.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_safety_wit_141 : p093_encode_safety_wit_141.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof. Admitted.

Lemma proof_of_p093_encode_entail_wit_3 : p093_encode_entail_wit_3.
Proof. Admitted.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof. Admitted.

Lemma proof_of_p093_encode_partial_solve_wit_1_pure : p093_encode_partial_solve_wit_1_pure.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_1_aux : p093_encode_partial_solve_wit_1_aux.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_1 : p093_encode_partial_solve_wit_1.
Proof.
  unfold p093_encode_partial_solve_wit_1.
  intros. unfold p093_encode_partial_solve_wit_1_aux.
  pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_2_pure : p093_encode_partial_solve_wit_2_pure.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_2_aux : p093_encode_partial_solve_wit_2_aux.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_2 : p093_encode_partial_solve_wit_2.
Proof.
  unfold p093_encode_partial_solve_wit_2.
  intros. unfold p093_encode_partial_solve_wit_2_aux.
  pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_3 : p093_encode_partial_solve_wit_3.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_4 : p093_encode_partial_solve_wit_4.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_5 : p093_encode_partial_solve_wit_5.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_6 : p093_encode_partial_solve_wit_6.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_7 : p093_encode_partial_solve_wit_7.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_8 : p093_encode_partial_solve_wit_8.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_9 : p093_encode_partial_solve_wit_9.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_10 : p093_encode_partial_solve_wit_10.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_11 : p093_encode_partial_solve_wit_11.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_12 : p093_encode_partial_solve_wit_12.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_13 : p093_encode_partial_solve_wit_13.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_14 : p093_encode_partial_solve_wit_14.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_15 : p093_encode_partial_solve_wit_15.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_16 : p093_encode_partial_solve_wit_16.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_17 : p093_encode_partial_solve_wit_17.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_18 : p093_encode_partial_solve_wit_18.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

Lemma proof_of_p093_encode_partial_solve_wit_19 : p093_encode_partial_solve_wit_19.
Proof.
  intros. pre_process_default; try (entailer!; cancel; entailer!; lia).
Qed.

