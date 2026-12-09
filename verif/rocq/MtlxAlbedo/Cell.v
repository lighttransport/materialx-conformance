(** Cell checks: every leaf of a cell satisfies [leafClaim], the statement Lean's
    [MtlxSpec.Certified.RocqLeafClaim] takes as its hypothesis (same programs, same numbers). *)

From Stdlib Require Import ZArith Reals Lra List Uint63.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
From MtlxAlbedo Require Import Prog Leaf Programs.
Import ListNotations.

(** A rational [n/d] as a pair. *)
Definition qR (q : Z * Z) : R := (IZR (fst q) / IZR (snd q))%R.

Definition leafClaim (iso : bool) (muLo muHi alLo alHi etaLo etaHi fl a b c d U : Z * Z) : Prop :=
  forall mu al eta u v : R,
    (qR muLo <= mu)%R -> (mu <= qR muHi)%R -> (qR alLo <= al)%R -> (al <= qR alHi)%R ->
    (qR etaLo <= eta)%R -> (eta <= qR etaHi)%R -> (qR a <= u)%R -> (u <= qR b)%R ->
    (qR c <= v)%R -> (v <= qR d)%R ->
    let st := rstage half0Root half1Root half2Root mu al eta (rrun halfProg (renv6 mu al eta u v)) in
    let F := rget (rrun fresnelProg st) fresnelRoot in
    let Rf := if iso then rget (rrun isoRProg st) isoRRoot else rget (rrun anisoRProg st) anisoRRoot in
    let T := if iso then rget (rrun isoTProg st) isoTRoot else rget (rrun anisoTProg st) anisoTRoot in
    (qR fl <= F)%R -> (0 <= F)%R -> (F <= 1)%R -> (0 <= Rf)%R -> (Rf <= 1)%R ->
    (0 <= T)%R -> (T <= 1)%R -> (F * Rf + (1 - F) * T <= qR U)%R.

Record cellNumbers := { muLo : Z * Z; muHi : Z * Z; alLo : Z * Z; alHi : Z * Z;
  etaLo : Z * Z; etaHi : Z * Z; fresnelFloor : Z * Z }.

(** A certified leaf: (iso, a, b, c, d, U). *)
Definition leaf := (bool * (Z * Z) * (Z * Z) * (Z * Z) * (Z * Z) * (Z * Z))%type.

(** A leaf written with machine-integer literals, which Rocq parses much faster than [Z]
    numerals; the generator keeps every number below [2^62]. *)
Definition mkLeaf (iso : bool) (a1 a2 b1 b2 c1 c2 d1 d2 u1 u2 : int) : leaf :=
  (iso, (Uint63.to_Z a1, Uint63.to_Z a2), (Uint63.to_Z b1, Uint63.to_Z b2),
   (Uint63.to_Z c1, Uint63.to_Z c2), (Uint63.to_Z d1, Uint63.to_Z d2),
   (Uint63.to_Z u1, Uint63.to_Z u2)).

Definition leafClaimOf (P : cellNumbers) (l : leaf) : Prop :=
  let '(iso, a, b, c, d, U) := l in
  leafClaim iso P.(muLo) P.(muHi) P.(alLo) P.(alHi) P.(etaLo) P.(etaHi) P.(fresnelFloor) a b c d U.

Definition hullQ (p q : Z * Z) : I.type := hullI (fst p) (snd p) (fst q) (snd q).

Definition leafCheck (P : cellNumbers) (l : leaf) : bool :=
  let '(iso, a, b, c, d, U) := l in
  leafOk halfProg fresnelProg (if iso then isoRProg else anisoRProg)
    (if iso then isoTProg else anisoTProg) half0Root half1Root half2Root fresnelRoot
    (if iso then isoRRoot else anisoRRoot) (if iso then isoTRoot else anisoTRoot)
    (atLeastI (fst P.(fresnelFloor)) (snd P.(fresnelFloor))) (hullQ P.(muLo) P.(muHi)) (hullQ P.(alLo) P.(alHi))
    (hullQ P.(etaLo) P.(etaHi)) (hullQ a b) (hullQ c d) (fst U) (snd U).

(** The interval upper bound of a leaf's value, for the generator. *)
Definition leafUpper (P : cellNumbers) (l : leaf) : I.F.type :=
  let '(iso, a, b, c, d, _) := l in
  I.upper (leafValue halfProg fresnelProg (if iso then isoRProg else anisoRProg)
    (if iso then isoTProg else anisoTProg) half0Root half1Root half2Root fresnelRoot
    (if iso then isoRRoot else anisoRRoot) (if iso then isoTRoot else anisoTRoot)
    (atLeastI (fst P.(fresnelFloor)) (snd P.(fresnelFloor))) (hullQ P.(muLo) P.(muHi)) (hullQ P.(alLo) P.(alHi))
    (hullQ P.(etaLo) P.(etaHi)) (hullQ a b) (hullQ c d)).

Theorem leafCheck_sound (P : cellNumbers) (l : leaf) : leafCheck P l = true -> leafClaimOf P l.
Proof.
  destruct l as [[[[[iso a] b] c] d] U]. unfold leafCheck, leafClaimOf, leafClaim, hullQ, qR. cbv beta iota.
  intros hok mu al eta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. intros hfl hF0 hF1 hR0 hR1 hT0 hT1.
  pose proof (atLeastI_sound _ _ _ hfl) as cfl.
  destruct iso;
    exact (leafOk_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mu al eta u v hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1)).
Qed.

Theorem cellCheck_sound (P : cellNumbers) (ls : list leaf) :
  forallb (leafCheck P) ls = true -> Forall (leafClaimOf P) ls.
Proof.
  intro h. apply Forall_forall. intros l hl.
  apply leafCheck_sound. exact (proj1 (forallb_forall _ _) h l hl).
Qed.
