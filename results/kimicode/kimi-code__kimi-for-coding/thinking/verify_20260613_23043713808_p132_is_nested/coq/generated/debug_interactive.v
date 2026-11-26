Require Import Coq.ZArith.ZArith.
Require Import Lia.
From SimpleC.EE.CAV.verify_20260613_23043713808_p132_is_nested Require Import p132_is_nested_goal p132_is_nested_proof_auto p132_is_nested_lib.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

Lemma test : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 91 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    Show.
    all: dump_pre_spatial; try lia; try assumption; try reflexivity.
Abort.
