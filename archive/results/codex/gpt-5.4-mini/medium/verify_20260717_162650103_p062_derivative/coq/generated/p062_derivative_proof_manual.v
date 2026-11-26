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
From SimpleC.EE.CAV.verify_20260717_162650103_p062_derivative Require Import p062_derivative_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p062_derivative.
Local Open Scope sac.

Lemma proof_of_derivative_safety_wit_1 : derivative_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_derivative_safety_wit_2 : derivative_safety_wit_2.
Proof.
  pre_process.
  prop_apply (store_int_range (&("i")) i).
  Intros.
  change (Int.min_signed) with (-2147483648) in H.
  change (Int.max_signed) with (2147483647) in H.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_derivative_safety_wit_3 : derivative_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_derivative_safety_wit_4 : derivative_safety_wit_4.
Proof.
  left.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  destruct PreH5 as [_ Hrange].
  split_pures.
  - dump_pre_spatial.
    assert (Hbound : 1 <= i < Zlength input) by (split; [exact PreH2 | rewrite Hlen; exact PreH1]).
    specialize (Hrange i Hbound).
    lia.
  - dump_pre_spatial.
    assert (Hbound : 1 <= i < Zlength input) by (split; [exact PreH2 | rewrite Hlen; exact PreH1]).
    specialize (Hrange i Hbound).
    lia.
Qed.

Lemma proof_of_derivative_safety_wit_5 : derivative_safety_wit_5.
Proof.
  pre_process.
  prop_apply (store_int_range (&("xs_size")) xs_size_pre).
  Intros.
  change (Int.min_signed) with (-2147483648) in H.
  change (Int.max_signed) with (2147483647) in H.
  split_pures.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_derivative_safety_wit_6 : derivative_safety_wit_6.
Proof.
  pre_process.
  prop_apply (store_int_range (&("xs_size")) xs_size_pre).
  Intros.
  change (Int.min_signed) with (-2147483648) in H.
  change (Int.max_signed) with (2147483647) in H.
  split_pures.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_derivative_safety_wit_7 : derivative_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_derivative_entail_wit_1 : derivative_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre (xs_size_pre - 1)).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.undef_seg out_pre 0 (xs_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. simpl. reflexivity.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  left.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists (app output_prefix_2 (cons (i * Znth i input 0) nil)).
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial.
  - cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.seg out_pre 0 i (app output_prefix_2 (cons (i * Znth i input 0) nil))).
    cancel (IntArray.undef_seg out_pre i (xs_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH4. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial.
      unfold problem_62_prefix_z, derivative_62, derivative_from_62 in *.
      rewrite PreH6.
      clear PreH6.
      assert (Hn : Z.to_nat (i - 1) < length (tl input))%nat.
      {
        rewrite Zlength_correct.
        rewrite length_tl.
        destruct input as [|x xs].
        - contradiction PreH5; reflexivity.
        - simpl in *.
          rewrite Zlength_correct in Hlen.
          lia.
      }
      assert (Hsplit :
        firstn (Z.to_nat i) (tl input) =
        firstn (Z.to_nat (i - 1)) (tl input) ++
        nth (Z.to_nat (i - 1)) (tl input) 0 :: nil).
      {
        replace (Z.to_nat i) with (S (Z.to_nat (i - 1)))%nat by lia.
        rewrite firstn_skipSn by exact Hn.
        clear Hn.
        rewrite firstn_app.
        assert (Hlenprefix : length (firstn (Z.to_nat (i - 1)) (tl input)) = Z.to_nat (i - 1))
          by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        simpl.
        rewrite Nat.sub_0_r.
        reflexivity.
      }
      rewrite Hsplit.
      clear Hsplit.
      assert (Happ :
        derivative_from_62 1
          (firstn (Z.to_nat (i - 1)) (tl input) ++
           nth (Z.to_nat (i - 1)) (tl input) 0 :: nil) =
        app (derivative_from_62 1 (firstn (Z.to_nat (i - 1)) (tl input)))
            (cons ((Z.of_nat (length (firstn (Z.to_nat (i - 1)) (tl input))) + 1) *
                   nth (Z.to_nat (i - 1)) (tl input) 0) nil)).
      {
        generalize (firstn (Z.to_nat (i - 1)) (tl input)).
        intro l.
        induction l as [|a l IH]; intro b; simpl.
        - reflexivity.
        - rewrite IH.
          simpl.
          f_equal.
          lia.
      }
      rewrite Happ.
      clear Happ.
      assert (Hlenprefix : length (firstn (Z.to_nat (i - 1)) (tl input)) = Z.to_nat (i - 1))
        by (rewrite length_firstn; lia).
      rewrite Hlenprefix.
      clear Hlenprefix.
      assert (Hznth : nth (Z.to_nat (i - 1)) (tl input) 0 = Znth i input 0).
      {
        destruct input as [|x xs].
        - contradiction PreH5; reflexivity.
        - simpl.
          unfold Znth.
          rewrite nth_firstn by lia.
          reflexivity.
      }
      rewrite Hznth.
      clear Hznth.
      replace (Z.of_nat (Z.to_nat (i - 1)) + 1) with i by lia.
      reflexivity.
Qed.

Lemma proof_of_derivative_partial_solve_wit_1 : derivative_partial_solve_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i xs_pre i xs_size_pre input 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i xs_pre i 0 xs_size_pre input).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma proof_of_derivative_partial_solve_wit_2 : derivative_partial_solve_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.seg_split_to_missing_i out_pre 0 (i - 1) i
    (app output_prefix_2 (cons (i * Znth i input 0) nil)) 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i out_pre (i - 1) 0 i
      (app output_prefix_2 (cons (i * Znth i input 0) nil))).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.
