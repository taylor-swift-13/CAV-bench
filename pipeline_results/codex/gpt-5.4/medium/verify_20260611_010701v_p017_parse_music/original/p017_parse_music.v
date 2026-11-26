Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition note_beats (tok : list Z) : option Z :=
  match tok with
  | [111] => Some 4
  | [111; 124] => Some 2
  | [46; 124] => Some 1
  | _ => None
  end.

Fixpoint split_music_words_aux (chars current_rev : list Z) : list (list Z) :=
  match chars with
  | [] =>
      match current_rev with
      | [] => []
      | _ => [rev current_rev]
      end
  | c :: chars' =>
      if Z.eqb c 32 then
        match current_rev with
        | [] => split_music_words_aux chars' []
        | _ => rev current_rev :: split_music_words_aux chars' []
        end
      else split_music_words_aux chars' (c :: current_rev)
  end.

Definition split_music_words (chars : list Z) : list (list Z) :=
  split_music_words_aux chars [].

Fixpoint parse_music_tokens (tokens : list (list Z)) : list Z :=
  match tokens with
  | [] => []
  | tok :: tokens' =>
      match note_beats tok with
      | Some beats => beats :: parse_music_tokens tokens'
      | None => parse_music_tokens tokens'
      end
  end.

Definition parse_music_beats (chars : list Z) : list Z :=
  parse_music_tokens (split_music_words chars).

Definition parse_music_spec (chars beats : list Z) : Prop :=
  beats = parse_music_beats chars.
