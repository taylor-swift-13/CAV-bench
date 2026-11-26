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
From SimpleC.EE.CAV.verify_20260618_015023366_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p089_encrypt.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  pre_process.
  match goal with
  | Hrange : ascii_range ?xs |- _ =>
      unfold ascii_range in Hrange;
      assert (Hz : 0 <= Znth i xs 0 < 256) by (apply Hrange; lia);
      replace (Znth i (app xs (cons 0 nil)) 0) with (Znth i xs 0) by (rewrite app_Znth1; lia);
      entailer!;
      lia
  end.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  match goal with
  | Hrange : ascii_range ?xs |- _ =>
      unfold ascii_range in Hrange;
      assert (Hz : 0 <= Znth i xs 0 < 256) by (apply Hrange; lia);
      replace (Znth i (app xs (cons 0 nil)) 0) with (Znth i xs 0) by (rewrite app_Znth1; lia);
      entailer!;
      lia
  end.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | Hrange : ascii_range ?xs |- _ =>
      unfold ascii_range in Hrange;
      assert (Hz : 0 <= Znth i xs 0 < 256) by (apply Hrange; lia);
      replace (Znth i (app xs (cons 0 nil)) 0) with (Znth i xs 0) by (rewrite app_Znth1; lia);
      entailer!;
      lia
  end.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  entailer!.
  - rewrite Zsublist_nil by lia.
    unfold problem_89_spec.
    simpl.
    constructor.
  - rewrite CharArray.full_empty.
    entailer!.
    apply CharArray.undef_full_to_undef_seg.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  set (z := Znth i (app l (cons 0 nil)) 0).
  assert (Hz_eq : z = Znth i l 0).
  {
    unfold z.
    rewrite app_Znth1; lia.
  }
  assert (Hz_range : 97 <= z <= 122).
  {
    subst z.
    match goal with
    | Hpre : problem_89_pre l, Hascii : ascii_range l |- _ =>
        assert (Hzi : 0 <= i < Zlength l) by lia;
        revert i Hzi Hpre Hascii;
        induction l as [| a l IH]; intros j Hj Hpre0 Hascii0; simpl in *;
        [lia |];
        destruct Hpre0 as [Ha Hpre0];
        destruct (Z.eq_dec j 0) as [-> | Hj0]
    end.
    + rewrite Znth0_cons.
      unfold ascii_range in Hascii0.
      pose proof (Hascii0 0 ltac:(lia)).
      unfold is_lowercase_ascii in Ha.
      rewrite nat_ascii_embedding in Ha by lia.
      vm_compute in Ha.
      lia.
    + rewrite Znth_pos_cons by lia.
      apply IH; try lia.
      intros k Hk.
      apply Hascii0.
      lia.
  }
  assert (Hnew_range :
    97 <= signed_last_nbits (((((z + 4) - 97) % 26) + 97)) 8 <= 122).
  {
    rewrite signed_last_nbits_eq by lia.
    lia.
  }
  Exists (app out_prefix_2 (cons (signed_last_nbits (((((z + 4) - 97) % 26) + 97)) 8) nil)).
  split_pure_spatial.
  - subst z.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_prefix_2
        (cons (signed_last_nbits (((((Znth i (app l (cons 0 nil)) 0 + 4) - 97) % 26) + 97)) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - subst z.
    split_pures; try lia.
    + rewrite app_length. simpl. lia.
    + rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      match goal with
      | Hspec : problem_89_spec (sublist 0 i l) out_prefix_2 |- _ =>
          unfold problem_89_spec in Hspec |- *
      end.
      simpl.
      apply Forall2_app.
      * assumption.
      * constructor.
        -- replace (signed_last_nbits (((((Znth i l 0 + 4) - 97) % 26) + 97)) 8)
             with (((((Znth i l 0 + 4) - 97) % 26) + 97)) by (symmetry; apply signed_last_nbits_eq; lia).
           assert
             (Hz_cases :
               Znth i l 0 = 97 \/ Znth i l 0 = 98 \/ Znth i l 0 = 99 \/
               Znth i l 0 = 100 \/ Znth i l 0 = 101 \/ Znth i l 0 = 102 \/
               Znth i l 0 = 103 \/ Znth i l 0 = 104 \/ Znth i l 0 = 105 \/
               Znth i l 0 = 106 \/ Znth i l 0 = 107 \/ Znth i l 0 = 108 \/
               Znth i l 0 = 109 \/ Znth i l 0 = 110 \/ Znth i l 0 = 111 \/
               Znth i l 0 = 112 \/ Znth i l 0 = 113 \/ Znth i l 0 = 114 \/
               Znth i l 0 = 115 \/ Znth i l 0 = 116 \/ Znth i l 0 = 117 \/
               Znth i l 0 = 118 \/ Znth i l 0 = 119 \/ Znth i l 0 = 120 \/
               Znth i l 0 = 121 \/ Znth i l 0 = 122) by lia.
           destruct Hz_cases as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|->]]]]]]]]]]]]]]]]]]]]]]]];
             vm_compute; reflexivity.
        -- constructor.
    + intros k Hk.
      rewrite app_Znth1.
      * match goal with
        | Hnz : forall k : Z, 0 <= k /\ k < i -> Znth k out_prefix_2 0 <> 0 |- _ =>
            apply Hnz; lia
        end.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      assert (k = i) by lia.
      subst k.
      rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
      rewrite Zlength_cons, Zlength_nil.
      replace (i - Zlength out_prefix_2) with 0 by lia.
      rewrite Znth0_cons.
      pose proof Hnew_range.
      lia.
Qed.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite sublist_self in H8 by reflexivity.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
    rewrite CharArray.undef_seg_empty.
    entailer!.
  - split_pures; auto.
Qed.
