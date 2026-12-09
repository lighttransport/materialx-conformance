(** The albedo leaf check: an upper bound of the integrand on one (u,v) box for all parameters
    in the cell, mirroring Lean's [checkIsotropicAlbedoRange] / [checkRationalAlbedoRange].

    Stage 1 evaluates the half-vector program on (mu, alpha, eta, v, cos 2 pi u, sin 2 pi u).
    Stage 2 evaluates the Fresnel, reflection and transmission programs on
    (mu, alpha, eta, half_x, half_y, half_z). The leaf value is the convex combination
    [F R + (1 - F) T]. The facts [floor <= F <= 1] and [0 <= R, T <= 1] are premises: Lean proves
    them for its expressions ([albedoParameterFresnelFloor_sound], the unit-range lemmas). *)

From Stdlib Require Import ZArith Reals Lra List.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
From MtlxAlbedo Require Import Prog.
Import ListNotations.

(** [[n1/d1, n2/d2]], outward rounded. *)
Definition hullI (n1 d1 n2 d2 : Z) : I.type := I.bnd (I.lower (qI n1 d1)) (I.upper (qI n2 d2)).

Lemma not_empty_of_C (X : I.type) (x : R) : C X x -> Interval.not_empty (I.convert X).
Proof. intro h. now exists x. Qed.

Lemma lower_le (X : I.type) (q : R) :
  C X q -> match I.F.toX (I.lower X) with Xreal l => (l <= q)%R | Xnan => True end.
Proof.
  intro h. rewrite (I.lower_correct _ (not_empty_of_C _ _ h)). unfold C in h.
  destruct (I.convert X) as [|l u]; simpl; [exact I|].
  destruct l as [|l]; [exact I|]. simpl in h. tauto.
Qed.

Lemma upper_ge (X : I.type) (q : R) :
  C X q -> match I.F.toX (I.upper X) with Xreal u => (q <= u)%R | Xnan => True end.
Proof.
  intro h. rewrite (I.upper_correct _ (not_empty_of_C _ _ h)). unfold C in h.
  destruct (I.convert X) as [|l u]; simpl; [exact I|].
  destruct u as [|u]; [exact I|]. destruct l; simpl in h; tauto.
Qed.

Lemma hullI_sound (n1 d1 n2 d2 : Z) (x : R) :
  (IZR n1 / IZR d1 <= x)%R -> (x <= IZR n2 / IZR d2)%R -> C (hullI n1 d1 n2 d2) x.
Proof.
  intros h1 h2. unfold C, hullI.
  pose proof (qI_sound n1 d1) as q1. pose proof (qI_sound n2 d2) as q2.
  rewrite I.bnd_correct.
  - generalize (lower_le _ _ q1) (upper_ge _ _ q2).
    destruct (I.F.toX (I.lower (qI n1 d1))); destruct (I.F.toX (I.upper (qI n2 d2))); simpl;
      intros; split; try exact I; lra.
  - apply I.valid_lb_lower, (not_empty_of_C _ _ q1).
  - apply I.valid_ub_upper, (not_empty_of_C _ _ q2).
Qed.

(** [[n/d, +oo)], outward rounded. *)
Definition atLeastI (n d : Z) : I.type := I.bnd (I.lower (qI n d)) I.F.nan.

Lemma atLeastI_sound (n d : Z) (x : R) : (IZR n / IZR d <= x)%R -> C (atLeastI n d) x.
Proof.
  intro h. unfold C, atLeastI. pose proof (qI_sound n d) as q.
  rewrite I.bnd_correct.
  - rewrite I.F'.nan_correct. generalize (lower_le _ _ q).
    destruct (I.F.toX (I.lower (qI n d))); simpl; intros; split; try exact I; lra.
  - apply I.valid_lb_lower, (not_empty_of_C _ _ q).
  - apply I.valid_ub_nan.
Qed.

(** A point interval at the upper end of [X] when that end is finite; otherwise [X]. *)
Definition pointUpper (X : I.type) : I.type :=
  if I.F.real (I.upper X) then I.bnd (I.upper X) (I.upper X) else X.

Lemma pointUpper_sound (X : I.type) (x : R) : C X x -> exists y, C (pointUpper X) y /\ (x <= y)%R.
Proof.
  intro hx. unfold pointUpper.
  destruct (I.F.real (I.upper X)) eqn:hr; [|now exists x; split; [|apply Rle_refl]].
  rewrite I.F.real_correct in hr.
  destruct (I.F.toX (I.upper X)) as [|y] eqn:hy; [discriminate|].
  exists y. split.
  - unfold C. rewrite I.bnd_correct.
    + rewrite hy. simpl. split; apply Rle_refl.
    + apply I.valid_lb_real. now rewrite hy.
    + apply I.valid_ub_real. now rewrite hy.
  - rewrite (I.upper_correct _ (not_empty_of_C _ _ hx)) in hy. unfold C in hx.
    destruct (I.convert X) as [|l u]; [discriminate|]. simpl in hy. subst u. simpl in hx. tauto.
Qed.

Definition twoPi : I.type := I.mul prec (I.fromZ prec 2) (I.pi prec).

Lemma twoPi_sound : C twoPi (2 * PI).
Proof.
  apply (I.mul_correct prec _ _ (Xreal 2) (Xreal PI)); [apply I.fromZ_correct | exact (I.pi_correct prec)].
Qed.

Section Leaf.

Variables (halfP fresP reflP tranP : list op) (h0 h1 h2 fRoot rRoot tRoot : nat).
(** The same programs with relative operand indices ([relProg]), which evaluate faster. *)
Variables (halfR fresR reflR tranR : list op).

(** The cosine and sine are computed once per leaf (the VM is call-by-value), not at every
    program read of inputs 4 and 5. *)
Definition env6 (mu al eta uI vI : I.type) : nat -> I.type :=
  let ang := I.mul prec twoPi uI in
  let c := I.cos prec ang in
  let s := I.sin prec ang in
  fun n => match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => vI
  | 4 => c | 5 => s | _ => eta
  end%nat.

Definition renv6 (mu al eta u v : R) (n : nat) : R :=
  match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => v
  | 4 => cos (2 * PI * u) | 5 => sin (2 * PI * u) | _ => eta
  end%nat.

Definition stage (mu al eta : I.type) (h : list I.type) (n : nat) : I.type :=
  match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => get h h0 | 4 => get h h1 | 5 => get h h2 | _ => eta
  end%nat.

Definition rstage (mu al eta : R) (h : list R) (n : nat) : R :=
  match n with
  | 0 => mu | 1 => al | 2 => eta | 3 => rget h h0 | 4 => rget h h1 | 5 => rget h h2 | _ => eta
  end%nat.

Definition unitI : I.type := hullI 0 1 1 1.

Definition leafValue (floorI mu al eta uI vI : I.type) : I.type :=
  let h := runR halfR (env6 mu al eta uI vI) in
  let st := stage mu al eta h in
  let f := I.meet (I.meet unitI floorI) (get (runR fresR st) fRoot) in
  let r := I.meet unitI (get (runR reflR st) rRoot) in
  let t := I.meet unitI (get (runR tranR st) tRoot) in
  let ru := pointUpper r in
  let tu := pointUpper t in
  I.add prec tu (I.mul prec f (I.sub prec ru tu)).

(** The leaf passes when [n/d] is at least the leaf value. *)
Definition leafOk (floorI mu al eta uI vI : I.type) (n d : Z) : bool :=
  match I.sign_large (I.sub prec (qI n d) (leafValue floorI mu al eta uI vI)) with
  | Xgt | Xeq => true
  | _ => false
  end.

Lemma renv6_sound (muI alI etaI uI vI : I.type) (mu al eta u v : R) :
  C muI mu -> C alI al -> C etaI eta -> C uI u -> C vI v ->
  forall n, C (env6 muI alI etaI uI vI n) (renv6 mu al eta u v n).
Proof.
  intros hm ha he hu hv n.
  assert (hang : C (I.mul prec twoPi uI) (2 * PI * u)) by exact (I.mul_correct prec _ _ _ _ twoPi_sound hu).
  unfold env6; cbv zeta.
  destruct n as [|[|[|[|[|[|n]]]]]]; simpl; auto.
  - exact (I.cos_correct prec _ _ hang).
  - exact (I.sin_correct prec _ _ hang).
Qed.

Theorem leafOk_sound (floorI muI alI etaI uI vI : I.type) (n d : Z) (mu al eta u v : R) :
  halfR = relProg halfP -> fresR = relProg fresP -> reflR = relProg reflP -> tranR = relProg tranP ->
  leafOk floorI muI alI etaI uI vI n d = true ->
  C muI mu -> C alI al -> C etaI eta -> C uI u -> C vI v ->
  let h := rrun halfP (renv6 mu al eta u v) in
  let st := rstage mu al eta h in
  let F := rget (rrun fresP st) fRoot in
  let Rf := rget (rrun reflP st) rRoot in
  let T := rget (rrun tranP st) tRoot in
  C floorI F -> (0 <= F <= 1)%R -> (0 <= Rf <= 1)%R -> (0 <= T <= 1)%R ->
  (F * Rf + (1 - F) * T <= IZR n / IZR d)%R.
Proof.
  intros eh ef er et hok hm ha he hu hv h st F Rf T hfl hF hR hT.
  pose proof (renv6_sound _ _ _ _ _ _ _ _ _ _ hm ha he hu hv) as henv.
  pose proof (run_sound halfP _ _ henv) as hh.
  assert (hst : forall k, C (stage muI alI etaI (run halfP (env6 muI alI etaI uI vI)) k) (st k)).
  { intro k. destruct k as [|[|[|[|[|[|k]]]]]]; simpl; auto. }
  assert (hunit : forall x, (0 <= x <= 1)%R -> C unitI x).
  { intros x hx. apply hullI_sound; replace (IZR 0 / IZR 1)%R with 0%R by (simpl; field);
      replace (IZR 1 / IZR 1)%R with 1%R by (simpl; field); lra. }
  set (Fi := I.meet (I.meet unitI floorI) (get (run fresP (stage muI alI etaI (run halfP (env6 muI alI etaI uI vI)))) fRoot)).
  set (Ri := I.meet unitI (get (run reflP (stage muI alI etaI (run halfP (env6 muI alI etaI uI vI)))) rRoot)).
  set (Ti := I.meet unitI (get (run tranP (stage muI alI etaI (run halfP (env6 muI alI etaI uI vI)))) tRoot)).
  assert (cF : C Fi F) by (apply I.meet_correct; [apply I.meet_correct; [now apply hunit | exact hfl] | exact (run_sound fresP _ _ hst fRoot)]).
  assert (cR : C Ri Rf) by (apply I.meet_correct; [now apply hunit | exact (run_sound reflP _ _ hst rRoot)]).
  assert (cT : C Ti T) by (apply I.meet_correct; [now apply hunit | exact (run_sound tranP _ _ hst tRoot)]).
  destruct (pointUpper_sound _ _ cR) as [ru [cru hru]].
  destruct (pointUpper_sound _ _ cT) as [tu [ctu htu]].
  assert (cV : C (I.add prec (pointUpper Ti) (I.mul prec Fi (I.sub prec (pointUpper Ri) (pointUpper Ti))))
                 (tu + F * (ru - tu))).
  { exact (I.add_correct prec _ _ _ _ ctu (I.mul_correct prec _ _ _ _ cF (I.sub_correct prec _ _ _ _ cru ctu))). }
  unfold leafOk, leafValue in hok. rewrite eh, ef, er, et, !run_relProg in hok. fold Fi Ri Ti in hok.
  pose proof (I.sub_correct prec _ _ _ _ (qI_sound n d) cV) as cD. simpl in cD.
  generalize (I.sign_large_correct (I.sub prec (qI n d) (I.add prec (pointUpper Ti) (I.mul prec Fi (I.sub prec (pointUpper Ri) (pointUpper Ti)))))).
  destruct (I.sign_large _) eqn:hs; try discriminate; intro hc.
  - specialize (hc _ cD). injection hc as hc. nra.
  - destruct (hc _ cD) as [_ hc']. simpl in hc'. nra.
Qed.

End Leaf.
