(* Thanks Adam Chlipala *)

Require Import Eqdep List Lia ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Attempt to substitute on every equation hypothesis in the goal. *)
Ltac subst_top :=
  match goal with
  | [ |- _ = _ -> _ ] => move=> ?; try subst
  | [ |- _ <> _ ] => move=> ?; try subst
  | [ |- _ ] => idtac
  end.

Ltac subst_top_all := repeat subst_top.

Ltac give A :=
  let H := fresh "H" in
  remember A as H; generalize dependent H.

Ltac intros_until A :=
  lazymatch goal with
  | [ |- A -> _ ] => idtac
  | [ |- _ ] => intro; intros_until A
  end.

Ltac revert_top :=
    match goal with
    | [ H : _ |- _ ] => revert H
    end.

Ltac reverts :=
  repeat revert_top.

Ltac reverts_until A :=
  lazymatch goal with
  | [ |- A -> _ ] => idtac
  | [ |- _ ] => revert_top; reverts_until A
  end.

(* Try f on all hypothesis until one succeeds. *)
Ltac try_until f :=
  match goal with
    | [ H : _ |- _ ] => f H
  end.

Ltac try_all f := repeat (try_until f).

Definition try_all_once_block_begin_ := True.
Definition try_all_once_block_end_ := True.

Ltac try_all_once_until_block_ f :=
  lazymatch goal with
  | [ |- try_all_once_block_end_ -> _ ] => intros _
  | [ |- _ ] => f (); try_all_once_until_block_ f
  end.

Ltac try_all_once f :=
  generalize (I : try_all_once_block_end_);
  reverts;
  try_all_once_until_block_
    ltac:(fun _ =>
            intro;
            lazymatch goal with
            | [ H : _ |- _ ] =>
                generalize (I : try_all_once_block_begin_);
                intros_until try_all_once_block_end_;
                try (f H);
                reverts_until try_all_once_block_begin_;
                intros _
            end).

(* Assert injectivity of constructor equation H. *)
Ltac cnstr_injective H :=
  injection H; clear H; subst_top_all.

Ltac cnstr_injective_ :=
  try_all cnstr_injective.

(* Succeed if x is in ls, ls is left-assoc tuple. *)
Ltac in_clist x ls :=
  match ls with
    | x => idtac
    | (_, x) => idtac
    | (?LS, _) => in_clist x LS
  end.

(* Apply f to elements of ls until one succeeds. *)
Ltac apply_until_clist f ls :=
  match ls with
    | (?LS, ?X) => f X || apply_until_clist f LS || fail 1
    | _ => f ls
  end.

(* Apply f to elements of ls. *)
Ltac apply_all_clist f ls :=
  match ls with
    | (?LS, ?X) => f X; apply_all_clist f LS
    | (_, _) => fail 1
    | _ => f ls
  end.


Ltac simplify_with to_invert :=
  let invert H F :=
    in_clist F to_invert;
    (inversion H; fail)
    || (inversion H; [idtac]; clear H; try subst)
  in
  match goal with
  | [ H : ex _ |- _ ] => case: H
  | [ H : ?F ?X = ?F ?Y |- ?G ] =>
      (assert (X = Y); [ assumption | fail 1 ])
      || (injection H; subst_top)
  | [ H : ?F ?X ?U = ?F ?Y ?V |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption | fail 1 ] ])
      || (injection H; subst_top)
  | [ H : ?F ?X ?U ?R = ?F ?Y ?V ?S |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption |
                                           assert (R = S); [ assumption | fail 1 ] ] ])
      || (injection H; subst_top)
  | [ H : ?F ?X ?U ?R ?A = ?F ?Y ?V ?S ?B |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption |
                                           assert (R = S); [ assumption |
                                                             assert (A = B); [ assumption | fail 1 ] ] ] ])
      || (injection H; subst_top)
  | [ H : ?F _   |- _ ] => invert H F
  | [ H : ?F _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : existT _ ?T _ = existT _ ?T _ |- _ ] => generalize (inj_pair2 _ _ _ _ _ H); clear H
  | [ H : existT _ _ _ = existT _ _ _ |- _ ] => inversion H; clear H
  | [ H : Some _ = Some _ |- _ ] => injection H; clear H
  end.

Ltac simplify_all_with to_invert :=
  repeat (simplify_with to_invert).

Ltac simplify :=
  simplify_with fail.

Ltac simplify_all :=
  simplify_all_with fail.

Ltac rw :=
  try_until ltac:(fun x => rewrite x).

Ltac rw_all :=
  try_all ltac:(fun x => rewrite x).

Ltac rw_with f :=
  try_until ltac:(fun x => rewrite x; f).

Ltac rw_all_with f :=
  try_all ltac:(fun x => rewrite x; f).

Ltac rewriter_by f :=
  autorewrite with core in *;
  repeat (rw_with f; autorewrite with core in * ).

Ltac rewriter :=
  rewriter_by ltac:(first [ solve [ eauto ] | idtac ]).


Hint Rewrite app_assoc.

Definition inst_marker_predicate_ (T : Type) (x : T) := True.

Ltac inst_ e trace :=
  match type of e with
  | forall x : _, _ =>
      match goal with
      | [ H : _ |- _ ] =>
          inst_ (e H) (trace, H)
      | _ => fail 2
      end
  | _ =>
      match trace with
      | (_, _) =>
          match goal with
          | [ H : inst_marker_predicate_ (trace, _) |- _ ] =>
              fail 1
          | _ =>
              let T := type of e in
              match type of T with
              | Prop =>
                  generalize e; intro;
                  assert (inst_marker_predicate_ (trace, tt)) by constructor
              | _ =>
                  apply_all_clist
                    ltac:(fun X =>
                            match goal with
                            | [ H : inst_marker_predicate_ (_, X) |- _ ] => fail 1
                            | _ => idtac
                            end) trace;
                  let i := fresh "i" in (pose (i := e);
                                         assert (inst_marker_predicate_ (trace, i)) by constructor)
              end
          end
      end
  end.

Ltac inst_clean_ :=
  repeat match goal with
         | [ H : inst_marker_predicate_ _ |- _ ] => clear H
         end.

Ltac inst :=
  try_all_once
    ltac:(fun H =>
            match type of H with
            | forall _ : _, _ => inst_ H H; inst_clean_
            end).


Ltac obvious_with to_invert :=
  simpl in *;
  intuition;
  try discriminate;
  try contradiction;
  try reflexivity;
  try subst;
  repeat (simplify_with to_invert; intuition; try subst);
  try congruence; eauto.

Ltac obvious :=
    obvious_with false.

Ltac crush_ lemmas to_invert :=
  obvious_with to_invert;
  match lemmas with
  | false => idtac
  | _ => repeat ((apply_until_clist ltac:(fun L => inst_ L L) lemmas
                  || try_until ltac:(fun L => inst_ L L));
                 repeat (simplify_with to_invert; intuition));
         inst_clean_
  end;
  obvious_with to_invert; obvious_with to_invert;
  try lia; try (exfalso; lia).

Ltac crush := crush_ false fail.

Ltac using_hypothesis :=
  repeat (match goal with | [ H : _ |- _ ] => eapply H end; crush); crush.
