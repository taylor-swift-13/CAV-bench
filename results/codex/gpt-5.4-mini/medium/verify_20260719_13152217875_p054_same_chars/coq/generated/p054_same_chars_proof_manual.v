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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.
From SimpleC.EE.CAV.verify_20260719_13152217875_p054_same_chars Require Import p054_same_chars_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p054_same_chars -----*)

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  entailer!.
  unfold same_chars_prefix.
  intros k Hk.
  lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  prop_apply CharArray.full_Zlength.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_54_spec, bool_of.
    simpl.
    rewrite !app_assoc.
    assert (Hconv : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l as [|a l IH]; simpl; [reflexivity | now rewrite IH]. }
    rewrite Hconv.
    clear Hconv.
    assert (Hl0 : Zlength l0 = n0).
    { match goal with
      | H : Zlength (app l0 (cons 0 nil)) = n0 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hl1 : Zlength l1 = n1).
    { match goal with
      | H : Zlength (app l1 (cons 0 nil)) = n1 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hi : i = n1) by lia; subst i.
    assert (H01 : forall z, In z l0 -> In z l1).
    { intros z Hz.
      apply In_nth with (d := 0) in Hz as [n [Hnth Hlt]].
      match goal with
      | Hsame : same_chars_all l0 l1 |- _ =>
          unfold same_chars_all, same_chars_prefix in Hsame;
          specialize (Hsame (Z.of_nat n));
          assert (0 <= Z.of_nat n < Zlength l0) by (split; [lia | rewrite Hl0; exact Hlt]);
          specialize (Hsame H);
          unfold Znth in Hsame;
          rewrite Hnth in Hsame;
          exact Hsame
      end.
    }
    assert (H10 : forall z, In z l1 -> In z l0).
    { intros z Hz.
      apply In_nth with (d := 0) in Hz as [n [Hnth Hlt]].
      match goal with
      | Hpref : same_chars_prefix n1 l1 l0 |- _ =>
          unfold same_chars_prefix in Hpref;
          specialize (Hpref (Z.of_nat n));
          assert (0 <= Z.of_nat n < n1) by (split; [lia | rewrite Hl1; exact Hlt]);
          specialize (Hpref H);
          unfold Znth in Hpref;
          rewrite Hnth in Hpref;
          exact Hpref
      end.
    }
    split; intro Hin.
    + apply in_map_iff in Hin as [z [Hz ->]].
      apply in_map_iff.
      exists z.
      split; [apply H01; exact Hz | reflexivity].
    + apply in_map_iff in Hin as [z [Hz ->]].
      apply in_map_iff.
      exists z.
      split; [apply H10; exact Hz | reflexivity].
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  prop_apply CharArray.full_Zlength.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_54_spec, bool_of.
    simpl.
    assert (Hconv : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l as [|a l IH]; simpl; [reflexivity | now rewrite IH]. }
    rewrite !Hconv.
    clear Hconv.
    assert (Hl0 : Zlength l0 = n0).
    { match goal with
      | H : Zlength (app l0 (cons 0 nil)) = n0 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hl1 : Zlength l1 = n1).
    { match goal with
      | H : Zlength (app l1 (cons 0 nil)) = n1 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hinj : forall z1 z2 : Z, 0 <= z1 < 256 -> 0 <= z2 < 256 -> ascii_of z1 = ascii_of z2 -> z1 = z2).
    { intros z1 z2 Hz1 Hz2 Heq.
      apply (f_equal nat_of_ascii) in Heq.
      rewrite !nat_ascii_embedding in Heq by lia.
      lia.
    }
    assert (Hz : In (Znth i (app (l1) (cons 0 nil)) 0) l1).
    { apply in_nth with (d := 0).
      rewrite Hl1 in *.
      apply Nat2Z.inj_lt in H5.
      simpl in H5.
      lia.
    }
    assert (Hc1 : In (ascii_of (Znth i (app (l1) (cons 0 nil)) 0)) (map ascii_of l1)).
    { apply in_map_iff.
      exists (Znth i (app (l1) (cons 0 nil)) 0).
      split; [exact Hz | reflexivity].
    }
    intro Hforall.
    specialize (Hforall (ascii_of (Znth i (app (l1) (cons 0 nil)) 0))).
    assert (Hnot : ~ In (ascii_of (Znth i (app (l1) (cons 0 nil)) 0)) (map ascii_of l0)).
    { intro Hin.
      apply in_map_iff in Hin as [z [Hz' Heq]].
      assert (z = Znth i (app (l1) (cons 0 nil)) 0).
      { apply Hinj; try (rewrite Hl0 in *; try (rewrite Hl1 in *); try lia).
        - rewrite Hl0. lia.
        - rewrite Hl1. lia.
        - exact Heq.
      }
      subst z.
      match goal with
      | Hnotin : ~ char_in (Znth i (app (l1) (cons 0 nil)) 0) l0 |- _ =>
          unfold char_in in Hnotin; contradiction
      end.
    }
    specialize (Hforall Hc1).
    contradiction.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  prop_apply CharArray.full_Zlength.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_54_spec, bool_of.
    simpl.
    assert (Hconv : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l as [|a l IH]; simpl; [reflexivity | now rewrite IH]. }
    rewrite !Hconv.
    clear Hconv.
    assert (Hl0 : Zlength l0 = n0).
    { match goal with
      | H : Zlength (app l0 (cons 0 nil)) = n0 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hl1 : Zlength l1 = n1).
    { match goal with
      | H : Zlength (app l1 (cons 0 nil)) = n1 + 1 |- _ =>
          rewrite Zlength_app in H; simpl in H; lia
      end.
    }
    assert (Hinj : forall z1 z2 : Z, 0 <= z1 < 256 -> 0 <= z2 < 256 -> ascii_of z1 = ascii_of z2 -> z1 = z2).
    { intros z1 z2 Hz1 Hz2 Heq.
      apply (f_equal nat_of_ascii) in Heq.
      rewrite !nat_ascii_embedding in Heq by lia.
      lia.
    }
    assert (Hz : In (Znth i (app (l0) (cons 0 nil)) 0) l0).
    { apply in_nth with (d := 0).
      rewrite Hl0 in *.
      apply Nat2Z.inj_lt in H5.
      simpl in H5.
      lia.
    }
    assert (Hc0 : In (ascii_of (Znth i (app (l0) (cons 0 nil)) 0)) (map ascii_of l0)).
    { apply in_map_iff.
      exists (Znth i (app (l0) (cons 0 nil)) 0).
      split; [exact Hz | reflexivity].
    }
    intro Hforall.
    specialize (Hforall (ascii_of (Znth i (app (l0) (cons 0 nil)) 0))).
    assert (Hnot : ~ In (ascii_of (Znth i (app (l0) (cons 0 nil)) 0)) (map ascii_of l1)).
    { intro Hin.
      apply in_map_iff in Hin as [z [Hz' Heq]].
      assert (z = Znth i (app (l0) (cons 0 nil)) 0).
      { apply Hinj; try (rewrite Hl0 in *; try (rewrite Hl1 in *); try lia).
        - rewrite Hl0. lia.
        - rewrite Hl1. lia.
        - exact Heq.
      }
      subst z.
      match goal with
      | Hnotin : ~ char_in (Znth i (app (l0) (cons 0 nil)) 0) l1 |- _ =>
          unfold char_in in Hnotin; contradiction
      end.
    }
    specialize (Hforall Hc0).
    contradiction.
Qed.
