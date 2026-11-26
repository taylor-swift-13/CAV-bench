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
From SimpleC.EE.CAV.verify_20260709_23172716646_p119_match_parens Require Import p119_match_parens_goal.
From SimpleC.EE.CAV.verify_20260709_23172716646_p119_match_parens Require Import p119_match_parens_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p119_match_parens.
Local Open Scope sac.

Lemma proof_of_p119_match_parens_entail_wit_1 : p119_match_parens_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_1 : p119_match_parens_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l1 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen: Zlength l1 = len1 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count + 1 = paren_level_upto (i + 1) l1).
      { match goal with
        | Hcount0: count = paren_level_upto i l1 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen: Zlength l1 = len1 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l1) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat i) l1); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_2 : p119_match_parens_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l1 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen: Zlength l1 = len1 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count - 1 = paren_level_upto (i + 1) l1).
      { match goal with
        | Hcount0: count = paren_level_upto i l1 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen: Zlength l1 = len1 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l1) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat i) l1); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_3 : p119_match_parens_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l1 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l1 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l1 = len1 |- _ =>
        destruct Hpre0 as [Hpre0 _];
        assert (Hi : 0 <= i < Zlength l1) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_4 : p119_match_parens_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l1 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l1 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l1 = len1 |- _ =>
        destruct Hpre0 as [Hpre0 _];
        assert (Hi : 0 <= i < Zlength l1) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_5 : p119_match_parens_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l1 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen: Zlength l1 = len1 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag i l1 |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count - 1 = paren_level_upto (i + 1) l1).
      { match goal with
        | Hcount0: count = paren_level_upto i l1 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen: Zlength l1 = len1 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l1) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat i) l1 then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_6 : p119_match_parens_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l1 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen: Zlength l1 = len1 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag i l1 |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count + 1 = paren_level_upto (i + 1) l1).
      { match goal with
        | Hcount0: count = paren_level_upto i l1 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen: Zlength l1 = len1 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l1) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat i) l1 then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_3 : p119_match_parens_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_eq : i = len1) by lia.
  subst i.
  assert (Hlevel_app : forall n : nat, (n <= Z.to_nat len1)%nat ->
    paren_level_upto_nat n l1 = paren_level_upto_nat n (l1 ++ l2)).
  { induction n as [| n IH]; intros Hn; simpl; auto.
    rewrite IH by lia.
    assert (Hlt_nat : (n < Z.to_nat len1)%nat) by lia.
    apply Nat2Z.inj_lt in Hlt_nat.
    rewrite Z2Nat.id in Hlt_nat by lia.
    match goal with
    | Hlen : Zlength l1 = len1 |- _ => rewrite <- Hlen in Hlt_nat
    end.
    rewrite app_Znth1 by lia.
    reflexivity. }
  assert (Hflag_app : forall n : nat, (n <= Z.to_nat len1)%nat ->
    paren_good_prefix_bool_nat n l1 = paren_good_prefix_bool_nat n (l1 ++ l2)).
  { induction n as [| n IH]; intros Hn; simpl; auto.
    rewrite IH by lia.
    replace (Z.of_nat n + 1) with (Z.of_nat (S n)) by lia.
    unfold paren_level_upto.
    rewrite Nat2Z.id.
    rewrite Hlevel_app by lia.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount : count = paren_level_upto len1 l1 |- _ => rewrite Hcount
      end.
      replace (len1 + 0) with len1 by lia.
      unfold paren_level_upto.
      rewrite Hlevel_app by lia.
      reflexivity.
    + match goal with
      | Hcan : can = paren_good_prefix_flag len1 l1 |- _ => rewrite Hcan
      end.
      replace (len1 + 0) with len1 by lia.
      unfold paren_good_prefix_flag.
      rewrite Hflag_app by lia.
      reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_1 : p119_match_parens_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 40).
      { match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
            rewrite app_Znth2 by (rewrite Hlen1; lia);
            rewrite Hlen1;
            replace (len1 + i - len1) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len1 + i)) + 1) with (len1 + (i + 1)) by lia.
      assert (Hcount : count + 1 = paren_level_upto (len1 + (i + 1)) (l1 ++ l2)).
      { match goal with
        | Hcount0: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 40).
        { match goal with
          | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
              rewrite app_Znth2 by (rewrite Hlen1; lia);
              rewrite Hlen1;
              replace (len1 + i - len1) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len1 + (i + 1)) (l1 ++ l2)) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat (len1 + i)) (l1 ++ l2)); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_2 : p119_match_parens_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 41).
      { match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
            rewrite app_Znth2 by (rewrite Hlen1; lia);
            rewrite Hlen1;
            replace (len1 + i - len1) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len1 + i)) + 1) with (len1 + (i + 1)) by lia.
      assert (Hcount : count - 1 = paren_level_upto (len1 + (i + 1)) (l1 ++ l2)).
      { match goal with
        | Hcount0: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 41).
        { match goal with
          | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
              rewrite app_Znth2 by (rewrite Hlen1; lia);
              rewrite Hlen1;
              replace (len1 + i - len1) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len1 + (i + 1)) (l1 ++ l2)) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat (len1 + i)) (l1 ++ l2)); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_3 : p119_match_parens_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l2 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l2 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l2 = len2 |- _ =>
        destruct Hpre0 as [_ Hpre0];
        assert (Hi : 0 <= i < Zlength l2) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_4 : p119_match_parens_entail_wit_4_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l2 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l2 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l2 = len2 |- _ =>
        destruct Hpre0 as [_ Hpre0];
        assert (Hi : 0 <= i < Zlength l2) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_5 : p119_match_parens_entail_wit_4_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 41).
      { match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
            rewrite app_Znth2 by (rewrite Hlen1; lia);
            rewrite Hlen1;
            replace (len1 + i - len1) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag (len1 + i) (l1 ++ l2) |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len1 + i)) + 1) with (len1 + (i + 1)) by lia.
      assert (Hcount : count - 1 = paren_level_upto (len1 + (i + 1)) (l1 ++ l2)).
      { match goal with
        | Hcount0: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 41).
        { match goal with
          | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
              rewrite app_Znth2 by (rewrite Hlen1; lia);
              rewrite Hlen1;
              replace (len1 + i - len1) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len1 + (i + 1)) (l1 ++ l2)) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat (len1 + i)) (l1 ++ l2) then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_6 : p119_match_parens_entail_wit_4_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 40).
      { match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
            rewrite app_Znth2 by (rewrite Hlen1; lia);
            rewrite Hlen1;
            replace (len1 + i - len1) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag (len1 + i) (l1 ++ l2) |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (len1 + (i + 1)) = S (Z.to_nat (len1 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len1 + i)) + 1) with (len1 + (i + 1)) by lia.
      assert (Hcount : count + 1 = paren_level_upto (len1 + (i + 1)) (l1 ++ l2)).
      { match goal with
        | Hcount0: count = paren_level_upto (len1 + i) (l1 ++ l2) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len1 + i) (l1 ++ l2) 0 = 40).
        { match goal with
          | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen2; lia);
              rewrite app_Znth2 by (rewrite Hlen1; lia);
              rewrite Hlen1;
              replace (len1 + i - len1) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len1 + (i + 1)) (l1 ++ l2)) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat (len1 + i)) (l1 ++ l2) then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_5 : p119_match_parens_entail_wit_5.
Proof.
  pre_process.
  assert (Hi_eq : i = len2) by lia.
  assert (Hcan0 : can = 0) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_1 : p119_match_parens_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l2 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen: Zlength l2 = len2 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count + 1 = paren_level_upto (i + 1) l2).
      { match goal with
        | Hcount0: count = paren_level_upto i l2 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l2) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat i) l2); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_2 : p119_match_parens_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l2 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen: Zlength l2 = len2 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count - 1 = paren_level_upto (i + 1) l2).
      { match goal with
        | Hcount0: count = paren_level_upto i l2 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l2) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat i) l2); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_3 : p119_match_parens_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l2 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l2 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l2 = len2 |- _ =>
        destruct Hpre0 as [_ Hpre0];
        assert (Hi : 0 <= i < Zlength l2) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_4 : p119_match_parens_entail_wit_6_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l2 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l2 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l2 = len2 |- _ =>
        destruct Hpre0 as [_ Hpre0];
        assert (Hi : 0 <= i < Zlength l2) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_5 : p119_match_parens_entail_wit_6_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l2 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen: Zlength l2 = len2 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag i l2 |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count - 1 = paren_level_upto (i + 1) l2).
      { match goal with
        | Hcount0: count = paren_level_upto i l2 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 41, Hlen: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l2) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat i) l2 then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_6 : p119_match_parens_entail_wit_6_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto i l2 |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      match goal with
      | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen: Zlength l2 = len2 |- _ =>
          rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
          unfold paren_delta;
          rewrite Hchar
      end.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag i l2 |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
      assert (Hcount : count + 1 = paren_level_upto (i + 1) l2).
      { match goal with
        | Hcount0: count = paren_level_upto i l2 |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        match goal with
        | Hchar: Znth i (l2 ++ 0 :: nil) 0 = 40, Hlen: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen; lia);
            unfold paren_delta;
            rewrite Hchar
        end.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (i + 1) l2) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat i) l2 then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_7 : p119_match_parens_entail_wit_7.
Proof.
  pre_process.
  assert (Hi_eq : i = len2) by lia.
  subst i.
  assert (Hlevel_app : forall n : nat, (n <= Z.to_nat len2)%nat ->
    paren_level_upto_nat n l2 = paren_level_upto_nat n (l2 ++ l1)).
  { induction n as [| n IH]; intros Hn; simpl; auto.
    rewrite IH by lia.
    assert (Hlt_nat : (n < Z.to_nat len2)%nat) by lia.
    apply Nat2Z.inj_lt in Hlt_nat.
    rewrite Z2Nat.id in Hlt_nat by lia.
    match goal with
    | Hlen : Zlength l2 = len2 |- _ => rewrite <- Hlen in Hlt_nat
    end.
    rewrite app_Znth1 by lia.
    reflexivity. }
  assert (Hflag_app : forall n : nat, (n <= Z.to_nat len2)%nat ->
    paren_good_prefix_bool_nat n l2 = paren_good_prefix_bool_nat n (l2 ++ l1)).
  { induction n as [| n IH]; intros Hn; simpl; auto.
    rewrite IH by lia.
    replace (Z.of_nat n + 1) with (Z.of_nat (S n)) by lia.
    unfold paren_level_upto.
    rewrite Nat2Z.id.
    rewrite Hlevel_app by lia.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount : count = paren_level_upto len2 l2 |- _ => rewrite Hcount
      end.
      replace (len2 + 0) with len2 by lia.
      unfold paren_level_upto.
      rewrite Hlevel_app by lia.
      reflexivity.
    + match goal with
      | Hcan : can = paren_good_prefix_flag len2 l2 |- _ => rewrite Hcan
      end.
      replace (len2 + 0) with len2 by lia.
      unfold paren_good_prefix_flag.
      rewrite Hflag_app by lia.
      reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_1 : p119_match_parens_entail_wit_8_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 40).
      { match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
            rewrite app_Znth2 by (rewrite Hlen2; lia);
            rewrite Hlen2;
            replace (len2 + i - len2) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len2 + i)) + 1) with (len2 + (i + 1)) by lia.
      assert (Hcount : count + 1 = paren_level_upto (len2 + (i + 1)) (l2 ++ l1)).
      { match goal with
        | Hcount0: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 40).
        { match goal with
          | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
              rewrite app_Znth2 by (rewrite Hlen2; lia);
              rewrite Hlen2;
              replace (len2 + i - len2) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len2 + (i + 1)) (l2 ++ l1)) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat (len2 + i)) (l2 ++ l1)); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_2 : p119_match_parens_entail_wit_8_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 41).
      { match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
            rewrite app_Znth2 by (rewrite Hlen2; lia);
            rewrite Hlen2;
            replace (len2 + i - len2) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + unfold paren_good_prefix_flag.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len2 + i)) + 1) with (len2 + (i + 1)) by lia.
      assert (Hcount : count - 1 = paren_level_upto (len2 + (i + 1)) (l2 ++ l1)).
      { match goal with
        | Hcount0: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 41).
        { match goal with
          | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
              rewrite app_Znth2 by (rewrite Hlen2; lia);
              rewrite Hlen2;
              replace (len2 + i - len2) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len2 + (i + 1)) (l2 ++ l1)) = false).
      { apply Z.leb_gt.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      destruct (paren_good_prefix_bool_nat (Z.to_nat (len2 + i)) (l2 ++ l1)); reflexivity.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_3 : p119_match_parens_entail_wit_8_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l1 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l1 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l1 = len1 |- _ =>
        destruct Hpre0 as [Hpre0 _];
        assert (Hi : 0 <= i < Zlength l1) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_4 : p119_match_parens_entail_wit_8_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - exfalso.
    match goal with
    | Hpre0: problem_119_pre l1 l2,
      Hneq41: Znth i (l1 ++ 0 :: nil) 0 <> 41,
      Hneq40: Znth i (l1 ++ 0 :: nil) 0 <> 40,
      Hlen: Zlength l1 = len1 |- _ =>
        destruct Hpre0 as [Hpre0 _];
        assert (Hi : 0 <= i < Zlength l1) by (rewrite Hlen; lia);
        specialize (Hpre0 i Hi);
        rewrite app_Znth1 in Hneq41 by (rewrite Hlen; lia);
        rewrite app_Znth1 in Hneq40 by (rewrite Hlen; lia);
        destruct Hpre0; lia
    end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_5 : p119_match_parens_entail_wit_8_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 41).
      { match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
            rewrite app_Znth2 by (rewrite Hlen2; lia);
            rewrite Hlen2;
            replace (len2 + i - len2) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag (len2 + i) (l2 ++ l1) |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len2 + i)) + 1) with (len2 + (i + 1)) by lia.
      assert (Hcount : count - 1 = paren_level_upto (len2 + (i + 1)) (l2 ++ l1)).
      { match goal with
        | Hcount0: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 41).
        { match goal with
          | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 41, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
              rewrite app_Znth2 by (rewrite Hlen2; lia);
              rewrite Hlen2;
              replace (len2 + i - len2) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len2 + (i + 1)) (l2 ++ l1)) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat (len2 + i)) (l2 ++ l1) then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_6 : p119_match_parens_entail_wit_8_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    + match goal with
      | Hcount: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount
      end.
      unfold paren_level_upto.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 40).
      { match goal with
        | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
            rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
            rewrite app_Znth2 by (rewrite Hlen2; lia);
            rewrite Hlen2;
            replace (len2 + i - len2) with i by lia;
            exact Hchar
        end. }
      unfold paren_delta.
      rewrite Hchar_app.
      cbn. lia.
    + match goal with
      | Hcan: can = paren_good_prefix_flag (len2 + i) (l2 ++ l1) |- _ =>
          unfold paren_good_prefix_flag in Hcan |- *
      end.
      assert (Hnat : Z.to_nat (len2 + (i + 1)) = S (Z.to_nat (len2 + i))) by lia.
      rewrite Hnat. simpl.
      replace (Z.of_nat (Z.to_nat (len2 + i)) + 1) with (len2 + (i + 1)) by lia.
      assert (Hcount : count + 1 = paren_level_upto (len2 + (i + 1)) (l2 ++ l1)).
      { match goal with
        | Hcount0: count = paren_level_upto (len2 + i) (l2 ++ l1) |- _ => rewrite Hcount0
        end.
        unfold paren_level_upto.
        rewrite Hnat. simpl.
        rewrite Z2Nat.id by lia.
        assert (Hchar_app : Znth (len2 + i) (l2 ++ l1) 0 = 40).
        { match goal with
          | Hchar: Znth i (l1 ++ 0 :: nil) 0 = 40, Hlen1: Zlength l1 = len1, Hlen2: Zlength l2 = len2 |- _ =>
              rewrite app_Znth1 in Hchar by (rewrite Hlen1; lia);
              rewrite app_Znth2 by (rewrite Hlen2; lia);
              rewrite Hlen2;
              replace (len2 + i - len2) with i by lia;
              exact Hchar
          end. }
        unfold paren_delta.
        rewrite Hchar_app.
        cbn. lia. }
      assert (Hleb : Z.leb 0 (paren_level_upto (len2 + (i + 1)) (l2 ++ l1)) = true).
      { apply Z.leb_le.
        rewrite <- Hcount.
        lia. }
      rewrite Hleb.
      rewrite andb_true_r.
      match goal with
      | Hcan: can = (if paren_good_prefix_bool_nat (Z.to_nat (len2 + i)) (l2 ++ l1) then 1 else 0) |- _ =>
          exact Hcan
      end.
Qed.

Lemma proof_of_p119_match_parens_return_wit_1 : p119_match_parens_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    assert (Hi : i = len1) by lia.
    subst i.
    unfold problem_119_spec, bool_of.
    split.
    + discriminate.
    + intros [Hbal12 | Hbal21].
      * pose proof (proj1 (is_balanced_iff_scan (l1 ++ l2)) Hbal12) as [_ Hflag12].
        match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hbad: paren_good_prefix_flag (len1 + len2) (l1 ++ l2) = 0 |- _ =>
            rewrite Zlength_app, Hlen1, Hlen2 in Hflag12;
            rewrite Hbad in Hflag12;
            lia
        end.
      * pose proof (proj1 (is_balanced_iff_scan (l2 ++ l1)) Hbal21) as [_ Hflag21].
        match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hcanneq: can <> 1,
          Hcan: can = paren_good_prefix_flag (len2 + len1) (l2 ++ l1) |- _ =>
            rewrite Zlength_app, Hlen2, Hlen1 in Hflag21;
            rewrite <- Hcan in Hflag21;
            lia
        end.
Qed.

Lemma proof_of_p119_match_parens_return_wit_2 : p119_match_parens_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    assert (Hi : i = len1) by lia.
    subst i.
    unfold problem_119_spec, bool_of.
    split.
    + intros _.
      right.
      apply (proj2 (is_balanced_iff_scan (l2 ++ l1))).
      split.
      * assert (Htotal12 : paren_level_upto (Zlength (l1 ++ l2)) (l1 ++ l2) = 0).
        { match goal with
          | Hlen1: Zlength l1 = len1,
            Hlen2: Zlength l2 = len2,
            Htotal: paren_level_upto (len1 + len2) (l1 ++ l2) = 0 |- _ =>
              rewrite Zlength_app, Hlen1, Hlen2;
              exact Htotal
          end. }
        rewrite <- level_full_perm.
        exact Htotal12.
      * match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hcan1: can = 1,
          Hcan: can = paren_good_prefix_flag (len2 + len1) (l2 ++ l1) |- _ =>
            rewrite Zlength_app, Hlen2, Hlen1;
            rewrite <- Hcan;
            exact Hcan1
        end.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p119_match_parens_return_wit_3 : p119_match_parens_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    assert (Hi : i = len2) by lia.
    subst i.
    unfold problem_119_spec, bool_of.
    split.
    + intros _.
      left.
      apply (proj2 (is_balanced_iff_scan (l1 ++ l2))).
      split.
      * match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hcount0: count = 0,
          Hcount: count = paren_level_upto (len1 + len2) (l1 ++ l2) |- _ =>
            rewrite Zlength_app, Hlen1, Hlen2;
            rewrite <- Hcount;
            exact Hcount0
        end.
      * match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hcan1: can = 1,
          Hcan: can = paren_good_prefix_flag (len1 + len2) (l1 ++ l2) |- _ =>
            rewrite Zlength_app, Hlen1, Hlen2;
            rewrite <- Hcan;
            exact Hcan1
        end.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p119_match_parens_return_wit_4 : p119_match_parens_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; auto).
    assert (Hi : i = len2) by lia.
    subst i.
    unfold problem_119_spec, bool_of.
    split.
    + discriminate.
    + intros [Hbal12 | Hbal21].
      * pose proof (proj1 (is_balanced_iff_scan (l1 ++ l2)) Hbal12) as [Htotal12 _].
        match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hneq: count <> 0,
          Hcount: count = paren_level_upto (len1 + len2) (l1 ++ l2) |- _ =>
            rewrite Zlength_app, Hlen1, Hlen2 in Htotal12;
            rewrite <- Hcount in Htotal12;
            lia
        end.
      * pose proof (proj1 (is_balanced_iff_scan (l2 ++ l1)) Hbal21) as [Htotal21 _].
        assert (Htotal12 : paren_level_upto (Zlength (l1 ++ l2)) (l1 ++ l2) = 0).
        { rewrite level_full_perm. exact Htotal21. }
        match goal with
        | Hlen1: Zlength l1 = len1,
          Hlen2: Zlength l2 = len2,
          Hneq: count <> 0,
          Hcount: count = paren_level_upto (len1 + len2) (l1 ++ l2) |- _ =>
            rewrite Zlength_app, Hlen1, Hlen2 in Htotal12;
            rewrite <- Hcount in Htotal12;
            lia
        end.
Qed.
