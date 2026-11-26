Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260701_0012433934_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p144_simplify.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Ha : a = parse_digits (sublist 0 i lx),
      Hpref : forall j : Z, 0 <= j <= sx -> 0 <= parse_digits (sublist 0 j lx) <= ax,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range lx |- _ =>
        assert (Ha_bound : 0 <= a <= ax) by (rewrite Ha; apply Hpref; lia);
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Ha : a = parse_digits (sublist 0 i lx),
      Hpref : forall j : Z, 0 <= j <= sx -> 0 <= parse_digits (sublist 0 j lx) <= ax,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range lx |- _ =>
        assert (Ha_bound : 0 <= a <= ax) by (rewrite Ha; apply Hpref; lia);
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range lx |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range lx |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Ha : a = parse_digits (sublist 0 i lx),
      Hpref : forall j : Z, 0 <= j <= sx -> 0 <= parse_digits (sublist 0 j lx) <= ax,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Ha_bound : 0 <= a <= ax) by (rewrite Ha; apply Hpref; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Ha : a = parse_digits (sublist 0 i lx),
      Hpref : forall j : Z, 0 <= j <= sx -> 0 <= parse_digits (sublist 0 j lx) <= ax,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Ha_bound : 0 <= a <= ax) by (rewrite Ha; apply Hpref; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) i lx),
      Hsuff : forall j : Z, sx + 1 <= j <= Zlength lx -> 0 <= parse_digits (sublist (sx + 1) j lx) <= bx,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range lx |- _ =>
        assert (Hb_bound : 0 <= b <= bx) by (rewrite Hb; apply Hsuff; lia);
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) i lx),
      Hsuff : forall j : Z, sx + 1 <= j <= Zlength lx -> 0 <= parse_digits (sublist (sx + 1) j lx) <= bx,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range lx |- _ =>
        assert (Hb_bound : 0 <= b <= bx) by (rewrite Hb; apply Hsuff; lia);
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range lx |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range lx |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (lx ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts lx sx ax bx |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) i lx),
      Hsuff : forall j : Z, sx + 1 <= j <= Zlength lx -> 0 <= parse_digits (sublist (sx + 1) j lx) <= bx,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hb_bound : 0 <= b <= bx) by (rewrite Hb; apply Hsuff; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) i lx),
      Hsuff : forall j : Z, sx + 1 <= j <= Zlength lx -> 0 <= parse_digits (sublist (sx + 1) j lx) <= bx,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hb_bound : 0 <= b <= bx) by (rewrite Hb; apply Hsuff; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hc : c = parse_digits (sublist 0 i ln),
      Hpref : forall j : Z, 0 <= j <= sn -> 0 <= parse_digits (sublist 0 j ln) <= cn,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range ln |- _ =>
        assert (Hc_bound : 0 <= c <= cn) by (rewrite Hc; apply Hpref; lia);
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hc : c = parse_digits (sublist 0 i ln),
      Hpref : forall j : Z, 0 <= j <= sn -> 0 <= parse_digits (sublist 0 j ln) <= cn,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range ln |- _ =>
        assert (Hc_bound : 0 <= c <= cn) by (rewrite Hc; apply Hpref; lia);
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range ln |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range ln |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hc : c = parse_digits (sublist 0 i ln),
      Hpref : forall j : Z, 0 <= j <= sn -> 0 <= parse_digits (sublist 0 j ln) <= cn,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hc_bound : 0 <= c <= cn) by (rewrite Hc; apply Hpref; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hc : c = parse_digits (sublist 0 i ln),
      Hpref : forall j : Z, 0 <= j <= sn -> 0 <= parse_digits (sublist 0 j ln) <= cn,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hc_bound : 0 <= c <= cn) by (rewrite Hc; apply Hpref; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) i ln),
      Hsuff : forall j : Z, sn + 1 <= j <= Zlength ln -> 0 <= parse_digits (sublist (sn + 1) j ln) <= dn,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range ln |- _ =>
        assert (Hd_bound : 0 <= d <= dn) by (rewrite Hd; apply Hsuff; lia);
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) i ln),
      Hsuff : forall j : Z, sn + 1 <= j <= Zlength ln -> 0 <= parse_digits (sublist (sn + 1) j ln) <= dn,
      Hsafe : fraction_values_safe ax bx cn dn,
      Harange : ascii_range ln |- _ =>
        assert (Hd_bound : 0 <= d <= dn) by (rewrite Hd; apply Hsuff; lia);
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range ln |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Harange : ascii_range ln |- _ =>
        assert (Hdigit_bound : 0 <= Znth i (ln ++ 0 :: nil) 0 < 256) by
          (rewrite app_Znth1; [apply Harange; lia | lia]);
        lia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  match goal with
  | Hfp : fraction_parts ln sn cn dn |- _ =>
      unfold fraction_parts in Hfp;
      repeat match type of Hfp with
      | _ /\ _ => destruct Hfp as [? Hfp]
      end
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) i ln),
      Hsuff : forall j : Z, sn + 1 <= j <= Zlength ln -> 0 <= parse_digits (sublist (sn + 1) j ln) <= dn,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hd_bound : 0 <= d <= dn) by (rewrite Hd; apply Hsuff; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) i ln),
      Hsuff : forall j : Z, sn + 1 <= j <= Zlength ln -> 0 <= parse_digits (sublist (sn + 1) j ln) <= dn,
      Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        assert (Hd_bound : 0 <= d <= dn) by (rewrite Hd; apply Hsuff; lia);
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fraction_values_safe in H11.
    nia.
  - dump_pre_spatial.
    unfold fraction_values_safe in H11.
    nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        unfold fraction_values_safe in Hsafe;
        nia
    end.
  - dump_pre_spatial.
    match goal with
    | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
        unfold fraction_values_safe in Hsafe;
        nia
    end.
Qed.

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      rewrite Zsublist_nil by lia; reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx |- _ =>
      pose proof Hx as Hx_parts;
      unfold fraction_parts in Hx_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end
  end.
  assert (Hi_lt_sx : i < sx).
  {
    destruct (Z_lt_ge_dec i sx) as [|Hi_ge]; [lia|].
    assert (Hi_eq : i = sx) by lia.
    subst i.
    match goal with
    | Hneq : Znth sx (lx ++ 0 :: nil) 0 <> 47,
      Hslash : Znth sx lx 0 = 47 |- _ =>
        rewrite app_Znth1 in Hneq by lia;
        contradiction
    end.
  }
  assert (Hparse_snoc : forall (l : list Z) (z : Z),
             parse_digits (l ++ z :: nil) = parse_digits l * 10 + (z - 48)).
  {
    intros l z.
    unfold parse_digits, digit_value.
    assert (Haux : forall (l0 : list Z) (acc : Z),
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + (z - 48)).
    {
      intro l0.
      induction l0 as [|ch rest IH]; intros acc; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Ha : a = parse_digits (sublist 0 i lx) |- _ => rewrite Ha
    end.
    rewrite app_Znth1 by lia.
    rewrite <- Hparse_snoc.
    rewrite (sublist_split 0 (i + 1) i lx) by lia.
    rewrite (sublist_single 0 i lx) by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx |- _ =>
      pose proof Hx as Hx_parts;
      unfold fraction_parts in Hx_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end
  end.
  assert (Hi_eq : i = sx).
  {
    destruct (Z_lt_ge_dec i sx) as [Hi_lt|Hi_ge].
    - match goal with
      | Hchar : Znth i (lx ++ 0 :: nil) 0 = 47,
        Hdigits : forall k : Z, 0 <= k < sx -> digit_char (Znth k lx 0) |- _ =>
          pose proof (Hdigits i ltac:(lia)) as Hdigit;
          unfold digit_char in Hdigit;
          rewrite app_Znth1 in Hchar by lia;
          lia
      end.
    - lia.
  }
  subst i.
  assert (Ha_eq : a = ax).
  {
    match goal with
    | Ha : a = parse_digits (sublist 0 sx lx),
      Hnum : ax = parse_digits (sublist 0 sx lx) |- _ =>
        congruence
    end.
  }
  subst a.
  split_pure_spatial.
  - rewrite Ha_eq.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hb : b = 0 |- _ => rewrite Hb
    end.
    rewrite Zsublist_nil by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
  assert (Hparse_snoc : forall (l : list Z) (z : Z),
             parse_digits (l ++ z :: nil) = parse_digits l * 10 + (z - 48)).
  {
    intros l z.
    unfold parse_digits, digit_value.
    assert (Haux : forall (l0 : list Z) (acc : Z),
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + (z - 48)).
    {
      intro l0.
      induction l0 as [|ch rest IH]; intros acc; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) i lx) |- _ => rewrite Hb
    end.
    rewrite app_Znth1 by lia.
    rewrite <- Hparse_snoc.
    rewrite (sublist_split (sx + 1) (i + 1) i lx) by lia.
    rewrite (sublist_single 0 i lx) by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  assert (Hi_eq : i = lenx) by lia.
  subst i.
  assert (Hb_eq : b = bx).
  {
    match goal with
    | Hb : b = parse_digits (sublist (sx + 1) lenx lx),
      Hden : bx = parse_digits (sublist (sx + 1) (Zlength lx) lx),
      Hlen : Zlength lx = lenx |- _ =>
        rewrite Hb;
        rewrite Hlen in Hden;
        symmetry;
        exact Hden
    end.
  }
  subst b.
  split_pure_spatial.
  - rewrite Hb_eq.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof.
  pre_process.
  subst retval.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try solve [assumption | lia | rewrite Zsublist_nil by lia; reflexivity].
Qed.

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof.
  pre_process.
  match goal with
  | Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  assert (Hi_lt_sn : i < sn).
  {
    destruct (Z_lt_ge_dec i sn) as [|Hi_ge]; [lia|].
    assert (Hi_eq : i = sn) by lia.
    subst i.
    match goal with
    | Hneq : Znth sn (ln ++ 0 :: nil) 0 <> 47,
      Hslash : Znth sn ln 0 = 47 |- _ =>
        rewrite app_Znth1 in Hneq by lia;
        contradiction
    end.
  }
  assert (Hparse_snoc : forall (l : list Z) (z : Z),
             parse_digits (l ++ z :: nil) = parse_digits l * 10 + (z - 48)).
  {
    intros l z.
    unfold parse_digits, digit_value.
    assert (Haux : forall (l0 : list Z) (acc : Z),
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + (z - 48)).
    {
      intro l0.
      induction l0 as [|ch rest IH]; intros acc; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : c = parse_digits (sublist 0 i ln) |- _ => rewrite Hc
    end.
    rewrite app_Znth1 by lia.
    rewrite <- Hparse_snoc.
    rewrite (sublist_split 0 (i + 1) i ln) by lia.
    rewrite (sublist_single 0 i ln) by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_9 : p144_simplify_entail_wit_9.
Proof.
  pre_process.
  match goal with
  | Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  assert (Hi_eq : i = sn).
  {
    destruct (Z_lt_ge_dec i sn) as [Hi_lt|Hi_ge].
    - match goal with
      | Hchar : Znth i (ln ++ 0 :: nil) 0 = 47,
        Hdigits : forall k : Z, 0 <= k < sn -> digit_char (Znth k ln 0) |- _ =>
          pose proof (Hdigits i ltac:(lia)) as Hdigit;
          unfold digit_char in Hdigit;
          rewrite app_Znth1 in Hchar by lia;
          lia
      end.
    - lia.
  }
  subst i.
  assert (Hc_eq : c = cn).
  {
    match goal with
    | Hc : c = parse_digits (sublist 0 sn ln),
      Hnum : cn = parse_digits (sublist 0 sn ln) |- _ =>
        congruence
    end.
  }
  subst c.
  split_pure_spatial.
  - rewrite Hc_eq.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_10 : p144_simplify_entail_wit_10.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hd : d = 0 |- _ => rewrite Hd
    end.
    rewrite Zsublist_nil by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_11 : p144_simplify_entail_wit_11.
Proof.
  pre_process.
  assert (Hparse_snoc : forall (l : list Z) (z : Z),
             parse_digits (l ++ z :: nil) = parse_digits l * 10 + (z - 48)).
  {
    intros l z.
    unfold parse_digits, digit_value.
    assert (Haux : forall (l0 : list Z) (acc : Z),
      parse_digits_z_aux (l0 ++ z :: nil) acc =
      parse_digits_z_aux l0 acc * 10 + (z - 48)).
    {
      intro l0.
      induction l0 as [|ch rest IH]; intros acc; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    apply Haux.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) i ln) |- _ => rewrite Hd
    end.
    rewrite app_Znth1 by lia.
    rewrite <- Hparse_snoc.
    rewrite (sublist_split (sn + 1) (i + 1) i ln) by lia.
    rewrite (sublist_single 0 i ln) by lia.
    reflexivity.
Qed.

Lemma proof_of_p144_simplify_entail_wit_12 : p144_simplify_entail_wit_12.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  assert (Hi_eq : i = lenn) by lia.
  subst i.
  assert (Hd_eq : d = dn).
  {
    match goal with
    | Hd : d = parse_digits (sublist (sn + 1) lenn ln),
      Hden : dn = parse_digits (sublist (sn + 1) (Zlength ln) ln),
      Hlen : Zlength ln = lenn |- _ =>
        rewrite Hd;
        rewrite Hlen in Hden;
        symmetry;
        exact Hden
    end.
  }
  subst d.
  split_pure_spatial.
  - rewrite Hd_eq.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_13 : p144_simplify_entail_wit_13.
Proof.
  pre_process.
  match goal with
  | Hx : fraction_parts lx sx ax bx,
    Hn : fraction_parts ln sn cn dn |- _ =>
      pose proof Hx as Hx_parts;
      pose proof Hn as Hn_parts;
      unfold fraction_parts in Hx_parts;
      unfold fraction_parts in Hn_parts;
      repeat match type of Hx_parts with
      | _ /\ _ => destruct Hx_parts as [? Hx_parts]
      end;
      repeat match type of Hn_parts with
      | _ /\ _ => destruct Hn_parts as [? Hn_parts]
      end
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try solve
        [ assumption
        | lia
        | reflexivity
        | match goal with
          | Hsafe : fraction_values_safe ax bx cn dn |- _ =>
              unfold fraction_values_safe in Hsafe;
              nia
          end ].
Qed.

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_144_spec.
    exists sx, sn, ax, bx, cn, dn.
    split; [assumption|].
    split; [assumption|].
    unfold bool_of.
    simpl.
    symmetry.
    apply Z.eqb_neq.
    match goal with
    | Hrem : Z.rem product_num product_den <> 0,
      Hnum : product_num = ax * cn,
      Hden : product_den = bx * dn |- _ =>
        rewrite <- Hnum;
        rewrite <- Hden;
        exact Hrem
    end.
Qed.

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_144_spec.
    exists sx, sn, ax, bx, cn, dn.
    split; [assumption|].
    split; [assumption|].
    unfold bool_of.
    simpl.
    symmetry.
    apply Z.eqb_eq.
    match goal with
    | Hrem : Z.rem product_num product_den = 0,
      Hnum : product_num = ax * cn,
      Hden : product_den = bx * dn |- _ =>
        rewrite <- Hnum;
        rewrite <- Hden;
        exact Hrem
    end.
Qed.
