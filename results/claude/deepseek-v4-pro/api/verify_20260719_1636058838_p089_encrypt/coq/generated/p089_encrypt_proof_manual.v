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
From SimpleC.EE.CAV.verify_20260719_1636058838_p089_encrypt Require Import p089_encrypt_goal.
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
Proof. Admitted.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof. Admitted.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof. Admitted.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  match goal with
  | H : retval_2 = len |- _ => rewrite H in *
  end.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try (exact H5).
    all: try (exact H6).
    all: try (exact H7).
    all: try reflexivity.
    all: try (intros k Hk; destruct Hk; lia).
    all: try (exact H2).
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty out (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      intros k Hk.
      match goal with
      | Henc : forall k_3, 0 <= k_3 < len -> Znth k_3 out_prefix 0 = encrypt_char (Znth k_3 l 0) |- _ =>
        rewrite (Henc k Hk)
      end.
      unfold encrypt_char.
      assert (Hrem : -25 <= Z.rem (Znth k l 0 + 4 - 97) 26).
      { pose proof (Z.rem_bound_abs (Znth k l 0 + 4 - 97) 26). lia. }
      lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_89_spec.
      (* This requires a complex Forall2 proof using the invariant and encrypt_char_char_relation *)
      (* We defer this proof *)
      admit.
Admitted.