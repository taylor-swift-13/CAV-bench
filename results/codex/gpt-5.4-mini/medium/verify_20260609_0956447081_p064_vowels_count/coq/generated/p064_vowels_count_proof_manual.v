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
From SimpleC.EE.CAV.verify_20260609_0956447081_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  subst retval.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 85).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 85 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 73).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 73 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 65).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 65 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 111).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 111 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 101).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 101 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 97).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 97 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 105).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 105 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 117).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 117 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 69).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 69 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process.
  split_pures.
  assert (Hz : nth (Z.to_nat i) l 0 = 79).
  { match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = 79 |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H;
        exact H
    end.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l + 1).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hz.
    unfold is_regular_vowel.
    simpl.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pures.
  assert (Hn0 : is_regular_vowel (nth (Z.to_nat i) l 0) = false).
  { unfold is_regular_vowel.
    repeat match goal with
    | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
        rewrite app_Znth1 in H by lia;
        unfold Znth in H
    end.
    apply Z.eqb_neq in H8.
    apply Z.eqb_neq in H7.
    apply Z.eqb_neq in H6.
    apply Z.eqb_neq in H5.
    apply Z.eqb_neq in H4.
    apply Z.eqb_neq in H3.
    apply Z.eqb_neq in H2.
    apply Z.eqb_neq in H1.
    apply Z.eqb_neq in H0.
    apply Z.eqb_neq in H.
    rewrite H8, H7, H6, H5, H4, H3, H2, H1, H0, H.
    simpl.
    reflexivity.
  }
  assert (Hstep : count_regular_vowels_upto (i + 1) l = count_regular_vowels_upto i l).
  { rewrite count_regular_vowels_upto_succ by lia.
    rewrite Hn0.
    lia.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pures.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hcount : count = count_regular_vowels_list l).
  { match goal with
    | _ =>
        assert (Htmp : count = count_regular_vowels_upto len l) by assumption;
        assert (Hlen_nat : Z.to_nat len = length l) by (pose proof (Zlength_correct l) as Hz; lia);
        unfold count_regular_vowels_upto in Htmp;
        rewrite Hlen_nat in Htmp;
        rewrite firstn_all2 in Htmp by lia;
        simpl in Htmp;
        exact Htmp
    end.
  }
  assert (Hy : last_y_add l = 1).
  { unfold last_y_add.
    assert (Hlen : Zlength l = len) by assumption.
    rewrite Hlen.
    destruct (Z.eqb len 0) eqn:Hz; [lia|].
    assert (Htail : Znth (len - 1) (app l (cons 0 nil)) 0 = 121) by assumption.
    rewrite app_Znth1 in Htail by lia.
    rewrite Htail.
    unfold is_y.
    simpl.
    reflexivity.
  }
  entailer!.
  unfold problem_64_spec.
  rewrite Hcount.
  rewrite Hy.
  lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pures.
  assert (Hi : i = len) by lia.
  subst i.
  assert (Hcount : count = count_regular_vowels_list l).
  { match goal with
    | _ =>
        assert (Htmp : count = count_regular_vowels_upto len l) by assumption;
        assert (Hlen_nat : Z.to_nat len = length l) by (pose proof (Zlength_correct l) as Hz; lia);
        unfold count_regular_vowels_upto in Htmp;
        rewrite Hlen_nat in Htmp;
        rewrite firstn_all2 in Htmp by lia;
        simpl in Htmp;
        exact Htmp
    end.
  }
  assert (Hy : last_y_add l = 1).
  { unfold last_y_add.
    assert (Hlen : Zlength l = len) by assumption.
    rewrite Hlen.
    destruct (Z.eqb len 0) eqn:Hz; [lia|].
    assert (Htail : Znth (len - 1) (app l (cons 0 nil)) 0 = 89) by assumption.
    rewrite app_Znth1 in Htail by lia.
    rewrite Htail.
    unfold is_y.
    simpl.
    reflexivity.
  }
  entailer!.
  unfold problem_64_spec.
  rewrite Hcount.
  rewrite Hy.
  lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pures.
  assert (Hlen0 : Zlength l = 0).
  { destruct l as [|a tl].
    - reflexivity.
    - assert (Hlen : len = 0).
      { match goal with
        | Hle : len <= 0, Hge : 0 <= len |- _ =>
            apply Z.le_antisymm; [exact Hge | exact Hle]
        end.
      }
      match goal with
      | HlenEq : Zlength (a :: tl) = len |- _ =>
          rewrite Hlen in HlenEq;
          exact HlenEq
      end.
  }
  assert (HlenEq : Zlength l = len) by assumption.
  assert (Hlen : len = 0).
  { rewrite HlenEq in Hlen0.
    exact Hlen0.
  }
  subst len.
  assert (Hi : i = 0) by lia.
  subst i.
  assert (Hcount : count = 0).
  { match goal with
    | H : count = count_regular_vowels_upto 0 l |- _ =>
        unfold count_regular_vowels_upto in H;
        simpl in H;
        exact H
    end.
  }
  assert (Hl : l = (@nil Z)).
  { destruct l as [|a tl].
    - reflexivity.
    - pose proof (Zlength_correct (a :: tl)) as Hz.
      rewrite Zlength_correct in Hlen0.
      simpl in Hlen0.
      lia.
  }
  subst l.
  entailer!.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pures.
  assert (Hlen0 : Zlength l = 0).
  { destruct l as [|a tl].
    - reflexivity.
    - assert (Hlen : len = 0).
      { match goal with
        | Hle : len <= 0, Hge : 0 <= len |- _ =>
            apply Z.le_antisymm; [exact Hge | exact Hle]
        end.
      }
      match goal with
      | HlenEq : Zlength (a :: tl) = len |- _ =>
          rewrite Hlen in HlenEq;
          exact HlenEq
      end.
  }
  assert (HlenEq : Zlength l = len) by assumption.
  assert (Hlen : len = 0).
  { rewrite HlenEq in Hlen0.
    exact Hlen0.
  }
  subst len.
  assert (Hi : i = 0) by lia.
  subst i.
  assert (Hcount : count = 0).
  { match goal with
    | H : count = count_regular_vowels_upto 0 l |- _ =>
        unfold count_regular_vowels_upto in H;
        simpl in H;
        exact H
    end.
  }
  assert (Hl : l = (@nil Z)).
  { destruct l as [|a tl].
    - reflexivity.
    - pose proof (Zlength_correct (a :: tl)) as Hz.
      rewrite Zlength_correct in Hlen0.
      simpl in Hlen0.
      lia.
  }
  subst l.
  entailer!.
Qed.
