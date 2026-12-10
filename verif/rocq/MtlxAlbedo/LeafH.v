(** The half-map leaf check: an upper bound of [W (F R + (1 - F) T)] on one (x,y) box for all
    parameters in a box, where the half-map program computes the half vector and the weight [W]
    from (mu, alpha, eta, cos w, sin w, cos phi, sin phi, pi), [w = pi x / 2],
    [phi = 2 pi y - pi]. Lean's [visibleNormalAlbedo_eq_halfMap] turns these leaf bounds into the
    albedo bound; the facts [floor <= F <= 1], [0 <= R, T <= 1] and [0 <= W] are premises that
    Lean proves for its expressions. *)

From Stdlib Require Import ZArith Reals Lra List.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
From MtlxAlbedo Require Import Prog Leaf.
Import ListNotations.

Lemma piI_sound : C (I.pi prec) PI.
Proof. apply (I.pi_correct prec). Qed.

Definition halfPi : I.type := I.mul prec (I.pi prec) (qI 1 2).

Lemma halfPi_sound : C halfPi (PI / 2).
Proof.
  replace (PI / 2)%R with (PI * (IZR 1 / IZR 2))%R by (simpl; field).
  apply (I.mul_correct prec _ _ (Xreal PI) (Xreal (IZR 1 / IZR 2)));
    [apply (I.pi_correct prec) | apply qI_sound].
Qed.

(** [A ∩ B], or [A] when the intersection is empty (lower above upper): both contain any [x]
    that [A] and [B] contain, so the choice never matters for soundness. On back-facing boxes the
    Fresnel enclosure can lie below the floor, and an empty interval would poison the bound. *)
Definition safeMeet (A B : I.type) : I.type :=
  let m := I.meet A B in
  match I.F.cmp (I.lower m) (I.upper m) with
  | Xgt => A
  | _ => m
  end.

Lemma safeMeet_sound (A B : I.type) (x : R) : C A x -> C B x -> C (safeMeet A B) x.
Proof.
  intros ha hb. unfold safeMeet.
  destruct (I.F.cmp _ _); try exact (I.meet_correct _ _ _ ha hb). exact ha.
Qed.

Section LeafH.

Variables (hmapP fresP reflP tranP : list op) (hx hy hz wRoot fRoot rRoot tRoot : nat).
Variables (hmapR fresR reflR tranR : list op).

Definition env8 (mu al eta xI yI : I.type) : nat -> I.type :=
  let w := I.mul prec halfPi xI in
  let cw := I.cos prec w in
  let sw := I.sin prec w in
  let ph := I.sub prec (I.mul prec twoPi yI) (I.pi prec) in
  let ct := I.cos prec ph in
  let st := I.sin prec ph in
  let p := I.pi prec in
  fun n => match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => cw | 4 => sw | 5 => ct | 6 => st | 7 => p | _ => eta
  end%nat.

Definition renv8 (mu al eta x y : R) (n : nat) : R :=
  match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => cos (PI / 2 * x) | 4 => sin (PI / 2 * x)
  | 5 => cos (2 * PI * y - PI) | 6 => sin (2 * PI * y - PI) | 7 => PI | _ => eta
  end%nat.

Lemma renv8_sound (muI alI etaI xI yI : I.type) (mu al eta x y : R) :
  C muI mu -> C alI al -> C etaI eta -> C xI x -> C yI y ->
  forall n, C (env8 muI alI etaI xI yI n) (renv8 mu al eta x y n).
Proof.
  intros hm ha he hx' hy' n.
  assert (hw : C (I.mul prec halfPi xI) (PI / 2 * x)) by exact (I.mul_correct prec _ _ _ _ halfPi_sound hx').
  assert (hph : C (I.sub prec (I.mul prec twoPi yI) (I.pi prec)) (2 * PI * y - PI)).
  { exact (I.sub_correct prec _ _ _ _ (I.mul_correct prec _ _ _ _ twoPi_sound hy') piI_sound). }
  unfold env8; cbv zeta.
  destruct n as [|[|[|[|[|[|[|[|n]]]]]]]]; simpl; auto.
  - exact (I.cos_correct prec _ _ hw).
  - exact (I.sin_correct prec _ _ hw).
  - exact (I.cos_correct prec _ _ hph).
  - exact (I.sin_correct prec _ _ hph).
  - exact piI_sound.
Qed.

Definition leafValueH (floorI mu al eta xI yI : I.type) : I.type :=
  let g := runR hmapR (env8 mu al eta xI yI) in
  let st := stage hx hy hz mu al eta g in
  let f := safeMeet (safeMeet unitI (get (runR fresR st) fRoot)) floorI in
  let r := safeMeet unitI (get (runR reflR st) rRoot) in
  let t := safeMeet unitI (get (runR tranR st) tRoot) in
  let ru := pointUpper r in
  let tu := pointUpper t in
  I.mul prec (get g wRoot) (I.add prec tu (I.mul prec f (I.sub prec ru tu))).

Definition leafOkH (floorI mu al eta xI yI : I.type) (n d : Z) : bool :=
  match I.sign_large (I.sub prec (qI n d) (leafValueH floorI mu al eta xI yI)) with
  | Xgt | Xeq => true
  | _ => false
  end.

Theorem leafOkH_sound (floorI muI alI etaI xI yI : I.type) (n d : Z) (mu al eta x y : R) :
  hmapR = relProg hmapP -> fresR = relProg fresP -> reflR = relProg reflP -> tranR = relProg tranP ->
  leafOkH floorI muI alI etaI xI yI n d = true ->
  C muI mu -> C alI al -> C etaI eta -> C xI x -> C yI y ->
  let g := rrun hmapP (renv8 mu al eta x y) in
  let W := rget g wRoot in
  let st := rstage hx hy hz mu al eta g in
  let F := rget (rrun fresP st) fRoot in
  let Rf := rget (rrun reflP st) rRoot in
  let T := rget (rrun tranP st) tRoot in
  C floorI F -> (0 <= F <= 1)%R -> (0 <= Rf <= 1)%R -> (0 <= T <= 1)%R -> (0 <= W)%R ->
  (W * (F * Rf + (1 - F) * T) <= IZR n / IZR d)%R.
Proof.
  intros eh ef er et hok hm ha he hx' hy' g W st F Rf T hfl hF hR hT hW.
  pose proof (renv8_sound _ _ _ _ _ _ _ _ _ _ hm ha he hx' hy') as henv.
  pose proof (run_sound hmapP _ _ henv) as hg.
  set (gi := run hmapP (env8 muI alI etaI xI yI)).
  assert (hst : forall k, C (stage hx hy hz muI alI etaI gi k) (st k)).
  { intro k. destruct k as [|[|[|[|[|[|k]]]]]]; simpl; auto. }
  assert (hunit : forall z, (0 <= z <= 1)%R -> C unitI z).
  { intros z hz'. apply hullI_sound; replace (IZR 0 / IZR 1)%R with 0%R by (simpl; field);
      replace (IZR 1 / IZR 1)%R with 1%R by (simpl; field); lra. }
  set (Fi := safeMeet (safeMeet unitI (get (run fresP (stage hx hy hz muI alI etaI gi)) fRoot)) floorI).
  set (Ri := safeMeet unitI (get (run reflP (stage hx hy hz muI alI etaI gi)) rRoot)).
  set (Ti := safeMeet unitI (get (run tranP (stage hx hy hz muI alI etaI gi)) tRoot)).
  assert (cF : C Fi F) by (apply safeMeet_sound; [apply safeMeet_sound; [now apply hunit | exact (run_sound fresP _ _ hst fRoot)] | exact hfl]).
  assert (cR : C Ri Rf) by (apply safeMeet_sound; [now apply hunit | exact (run_sound reflP _ _ hst rRoot)]).
  assert (cT : C Ti T) by (apply safeMeet_sound; [now apply hunit | exact (run_sound tranP _ _ hst tRoot)]).
  destruct (pointUpper_sound _ _ cR) as [ru [cru hru]].
  destruct (pointUpper_sound _ _ cT) as [tu [ctu htu]].
  assert (cV : C (I.add prec (pointUpper Ti) (I.mul prec Fi (I.sub prec (pointUpper Ri) (pointUpper Ti))))
                 (tu + F * (ru - tu))).
  { exact (I.add_correct prec _ _ _ _ ctu (I.mul_correct prec _ _ _ _ cF (I.sub_correct prec _ _ _ _ cru ctu))). }
  assert (cWV : C (I.mul prec (get gi wRoot)
                     (I.add prec (pointUpper Ti) (I.mul prec Fi (I.sub prec (pointUpper Ri) (pointUpper Ti)))))
                  (W * (tu + F * (ru - tu)))).
  { exact (I.mul_correct prec _ _ _ _ (hg wRoot) cV). }
  unfold leafOkH, leafValueH in hok. rewrite eh, ef, er, et, !run_relProg in hok. fold gi Fi Ri Ti in hok.
  pose proof (I.sub_correct prec _ _ _ _ (qI_sound n d) cWV) as cD. simpl in cD.
  assert (hmono : (W * (F * Rf + (1 - F) * T) <= W * (tu + F * (ru - tu)))%R).
  { apply Rmult_le_compat_l; [exact hW | nra]. }
  generalize (I.sign_large_correct (I.sub prec (qI n d) (I.mul prec (get gi wRoot)
    (I.add prec (pointUpper Ti) (I.mul prec Fi (I.sub prec (pointUpper Ri) (pointUpper Ti))))))).
  destruct (I.sign_large _) eqn:hs; try discriminate; intro hc.
  - specialize (hc _ cD). injection hc as hc. nra.
  - destruct (hc _ cD) as [_ hc']. simpl in hc'. nra.
Qed.

End LeafH.
