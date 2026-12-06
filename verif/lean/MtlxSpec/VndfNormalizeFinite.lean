import MtlxSpec.VndfRawFiniteError

/-! Finite rounded length on a bulk VNDF raw-vector domain.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem f64 : exponent (0x42800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem v64 : value (0x42800000:Bits)=64 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem f128 : exponent (0x43000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem v128 : value (0x43000000:Bits)=128 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem f256 : exponent (0x43800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem v256 : value (0x43800000:Bits)=256 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem fqlo : exponent (0x2a800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem vqlo : value (0x2a800000:Bits)=1/4398046511104 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem frlo : exponent (0x35000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem vrlo : value (0x35000000:Bits)=1/2097152 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem frhi : exponent (0x41800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem vrhi : value (0x41800000:Bits)=16 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

private theorem square64 (x : Bits) (hf : exponent x<255) (hb : |value x|≤8) :
    exponent (mul x x).bits<255 ∧ 0≤value (mul x x).bits ∧ value (mul x x).bits≤64 := by
  rw [mul_of_finite x x hf hf]
  have h := roundRat_between (value x*value x) (sign x != sign x) 0 0x42800000 zf f64
    (by rw [zv];nlinarith) (by rw [v64];rcases abs_le.mp hb with ⟨hl,hu⟩;nlinarith)
  simpa only [zv,v64] using h

theorem bulkRaw_normSquared_range (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    exponent v.normSquaredF32<255 ∧ (1:Rat)/4398046511104≤value v.normSquaredF32 ∧ value v.normSquaredF32≤256 := by
  have hsx := square64 v.x hf.1 hx
  have hsy := square64 v.y hf.2.1 hy
  have hsz := square64 v.z hf.2.2 hz
  have hszlo : (1:Rat)/4398046511104≤value (mul v.z v.z).bits := by
    rw [mul_of_finite v.z v.z hf.2.2 hf.2.2]
    have h := roundRat_between (value v.z*value v.z) (sign v.z != sign v.z) 0x2a800000 0x42800000 fqlo f64
      (by rw [vqlo];nlinarith) (by rw [v64];rcases abs_le.mp hz with ⟨hl,hu⟩;nlinarith)
    simpa only [vqlo] using h.2.1
  let xy := (add (mul v.x v.x).bits (mul v.y v.y).bits).bits
  have hxy : exponent xy<255 ∧ 0≤value xy ∧ value xy≤128 := by
    dsimp only [xy]
    rw [add_of_finite _ _ hsx.1 hsy.1]
    have h := roundRat_between (value (mul v.x v.x).bits+value (mul v.y v.y).bits)
      (sign (mul v.x v.x).bits && sign (mul v.y v.y).bits) 0 0x43000000 zf f128
      (by rw [zv];linarith [hsx.2.1,hsy.2.1]) (by rw [v128];linarith [hsx.2.2,hsy.2.2])
    simpa only [zv,v128] using h
  change exponent (add xy (mul v.z v.z).bits).bits<255 ∧
    (1:Rat)/4398046511104≤value (add xy (mul v.z v.z).bits).bits ∧
    value (add xy (mul v.z v.z).bits).bits≤256
  rw [add_of_finite _ _ hxy.1 hsz.1]
  have h := roundRat_between (value xy+value (mul v.z v.z).bits)
    (sign xy && sign (mul v.z v.z).bits) 0x2a800000 0x43800000 fqlo f256
    (by rw [vqlo];linarith [hxy.2.1]) (by rw [v256];linarith [hxy.2.2,hsz.2.2])
  simpa only [vqlo,v256] using h

theorem bulkRaw_length_range (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    exponent v.lengthF32<255 ∧ (1:Rat)/2097152≤value v.lengthF32 ∧ value v.lengthF32≤16 := by
  have hq := bulkRaw_normSquared_range v hf hx hy hz hlo
  have hqL : (1:ℝ)/4398046511104≤(value v.normSquaredF32:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq.2.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  have hqU : (value v.normSquaredF32:ℝ)≤256 := by exact_mod_cast hq.2.2
  have hq0 : (0:ℝ)≤(value v.normSquaredF32:ℝ) := by linarith
  have hroot := Real.sq_sqrt hq0
  have hroot0 := Real.sqrt_nonneg (value v.normSquaredF32:ℝ)
  have hr := Enclosure.sqrt_contains ⟨0x35000000,0x41800000⟩ v.normSquaredF32 hq.1 (by exact_mod_cast hq0)
    ⟨⟨frlo,frhi⟩,by rw [vrlo];push_cast;nlinarith,by rw [vrhi];push_cast;nlinarith⟩
  refine ⟨hr.1,?_,?_⟩
  · have h := hr.2.2.1
    change (value (0x35000000:Bits):ℝ)≤(value v.lengthF32:ℝ) at h
    rw [vrlo] at h
    exact (Rat.cast_le (K := ℝ)).mp h
  · have h := hr.2.2.2
    change (value v.lengthF32:ℝ)≤(value (0x41800000:Bits):ℝ) at h
    rw [vrhi] at h
    exact_mod_cast h

theorem certifiedRawViewCap_bulk_z_lower (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (i j : Nat) (hj : j<16777216)
    (hbulk : j+64≤16777216) :
    (1:Rat)/2097152≤value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z := by
  have hs := (certifiedStretchedZ_properties ax ay view out h).1
  have hu := uniform24Bits_range j
  have hu1 : (value (uniform24Bits j):ℝ)<1 := by exact_mod_cast hu.2
  have hgrid : (value (uniform24Bits j):ℝ)=(j:ℝ)/16777216 := by
    rw [(uniform24Bits_spec j).2,Nat.mod_eq_of_lt hj]
    push_cast
    rfl
  have hjr : (j:ℝ)+64≤16777216 := by exact_mod_cast hbulk
  have hmargin : (64:ℝ)/16777216≤1-(value (uniform24Bits j):ℝ) := by rw [hgrid];linarith
  have href : (64:ℝ)/16777216≤rawViewCapReference ax ay
      (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) 2 := by
    change (64:ℝ)/16777216≤max 0 (exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2)
    have he : exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2=
        (1+exactStretchedView ax ay view 2)*(1-(value (uniform24Bits j):ℝ)) := by
      unfold exactViewCapHeight MtlxSpec.Transport.capZ
      ring
    have hm : (64:ℝ)/16777216≤exactViewCapHeight ax ay view j+exactStretchedView ax ay view 2 := by
      rw [he]
      nlinarith
    exact hm.trans (le_max_right _ _)
  have he := abs_le.mp (certifiedRawViewCap_z_error ax ay view out h i j hj)
  have hp : (1:ℝ)/2097152≤(value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z:ℝ) := by linarith [he.1]
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hp


theorem rawReference_component_bound (ax ay : Bits) (V C : MtlxSpec.Transport.Vec)
    (ha0 : 0≤value ax) (ha1 : value ax≤1) (hb0 : 0≤value ay) (hb1 : value ay≤1)
    (hV : MtlxSpec.Transport.dot V V=1) (hC : MtlxSpec.Transport.dot C C=1) (k : Fin 3) :
    |rawViewCapReference ax ay V C k|≤2 := by
  have hv := unitVector_component_bound V hV
  have hc := unitVector_component_bound C hC
  have hs (i : Fin 3) : |C i+V i|≤2 := (abs_add_le _ _).trans (by linarith [hv i,hc i])
  have har0 : (0:ℝ)≤(value ax:ℝ) := by exact_mod_cast ha0
  have har1 : (value ax:ℝ)≤1 := by exact_mod_cast ha1
  have hbr0 : (0:ℝ)≤(value ay:ℝ) := by exact_mod_cast hb0
  have hbr1 : (value ay:ℝ)≤1 := by exact_mod_cast hb1
  fin_cases k
  · change |(value ax:ℝ)*(C 0+V 0)|≤2
    rw [abs_mul,abs_of_nonneg har0]
    exact (mul_le_mul har1 (hs 0) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · change |(value ay:ℝ)*(C 1+V 1)|≤2
    rw [abs_mul,abs_of_nonneg hbr0]
    exact (mul_le_mul hbr1 (hs 1) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · change |max 0 (C 2+V 2)|≤2
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) ((le_abs_self _).trans (hs 2))

theorem certifiedRawViewCap_bounds (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) :
    (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).Finite ∧
    ∀ k<3, |value (vecComponent (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))) k)|≤8 := by
  obtain ⟨hf,hx,hy,hz⟩ := certifiedRawViewCap_global ax ay view out h hax hay i j hi hj
  obtain ⟨hinput,_,_,_,_,_⟩ := certifyStretchedView_sources ax ay view out h
  have href := rawReference_component_bound ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j)
    hinput.2.2.2.1.le hax hinput.2.2.2.2.1.le hay
    (exactStretchedView_unit_of_certificate ax ay view out h) (exactViewCapPoint_unit_of_certificate ax ay view out h i j)
  have hb (a : Rat) (ha : a≤1) : (a:ℝ)*(1/256+52/16777216)+9/16777216≤1 := by
    have har : (a:ℝ)≤1 := by exact_mod_cast ha
    nlinarith
  have hxs := hx.trans (hb _ hax)
  have hys := hy.trans (hb _ hay)
  have hzs := hz.trans (by norm_num : (1:ℝ)/256+52/16777216≤1)
  refine ⟨hf,?_⟩
  intro k hk
  apply (Rat.cast_le (K := ℝ)).mp
  have he : |(value (vecComponent (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))) k):ℝ)-
      rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) ⟨k,hk⟩|≤1 := by
    interval_cases k
    · exact hxs
    · exact hys
    · exact hzs
  have ha := abs_add_le ((value (vecComponent (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
    (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))) k):ℝ)-
    rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) ⟨k,hk⟩)
    (rawViewCapReference ax ay (exactStretchedView ax ay view) (exactViewCapPoint ax ay view i j) ⟨k,hk⟩)
  rw [sub_add_cancel] at ha
  have hr := href ⟨k,hk⟩
  have hh : |(value (vecComponent (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
    (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))) k):ℝ)|≤8 := by linarith
  simpa only [Rat.cast_abs,Rat.cast_ofNat] using hh

theorem certifiedRawViewCap_length (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216) :
    let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
    exponent raw.lengthF32<255 ∧ (1:Rat)/2097152≤value raw.lengthF32 ∧ value raw.lengthF32≤16 := by
  have hb := certifiedRawViewCap_bounds ax ay view out h hax hay i j hi hj
  exact bulkRaw_length_range _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega))
    (certifiedRawViewCap_bulk_z_lower ax ay view out h i j hj hbulk)


theorem bulkRaw_normalize_finite (v : BitVec3) (hf : v.Finite)
    (hx : |value v.x|≤8) (hy : |value v.y|≤8) (hz : |value v.z|≤8)
    (hlo : (1:Rat)/2097152≤value v.z) :
    v.normalizeF32.Finite ∧ guardedNormalizeF32 v=v.normalizeF32 := by
  have hl := bulkRaw_length_range v hf hx hy hz hlo
  have hp : 0<value v.lengthF32 := by linarith [hl.2.1]
  have hn := finite_isZero_false_of_value_ne v.lengthF32 hl.1 hp.ne'
  have hof : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
  have htopf : exponent (0x4a000000:Bits)<255 := by norm_num [exponent,magnitude]
  have htopv : value (0x4a000000:Bits)=2097152 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
  have hi : exponent v.inverseLengthF32<255 ∧ 0≤value v.inverseLengthF32 ∧ value v.inverseLengthF32≤2097152 := by
    unfold BitVec3.inverseLengthF32
    rw [div_of_finite_nonzero oneBits v.lengthF32 hof hl.1 hn,oneBits_value]
    have h := roundRat_between (1/value v.lengthF32) (sign oneBits != sign v.lengthF32) 0 0x4a000000 zf htopf
      (by rw [zv];positivity) (by rw [htopv];apply (div_le_iff₀ hp).mpr;nlinarith [hl.2.1])
    simpa only [zv,htopv] using h
  have hmul (x : Bits) (hxf : exponent x<255) (hxb : |value x|≤8) : exponent (mul x v.inverseLengthF32).bits<255 := by
    have hprod : |value x*value v.inverseLengthF32|≤16777216 := by
      rw [abs_mul,abs_of_nonneg hi.2.1]
      exact (mul_le_mul hxb hi.2.2 hi.2.1 (by norm_num)).trans_eq (by norm_num)
    have hmax : (16777216:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
    exact (mul_global_error x v.inverseLengthF32 hxf hi.1 (hprod.trans_lt hmax)).1
  refine ⟨⟨hmul v.x hf.1 hx,hmul v.y hf.2.1 hy,hmul v.z hf.2.2 hz⟩,?_⟩
  unfold guardedNormalizeF32
  rw [f32LEZero_finite _ hl.1]
  simp [not_le.mpr hp]

def verifiedVndfHalfF32 (ax ay : Bits) (view : BitVec3) (azimuth height : Bits) : BitVec3 :=
  let s := stretchedViewF32 ax ay view
  guardedNormalizeF32 (rawViewCapF32 ax ay s (capPointF32 s.z azimuth height))

theorem certifiedVndfHalf_bulk_finite (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (i j : Nat) (hi : i<16777216) (hj : j<16777216) (hbulk : j+64≤16777216) :
    (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).Finite := by
  have hb := certifiedRawViewCap_bounds ax ay view out h hax hay i j hi hj
  have hn := bulkRaw_normalize_finite _ hb.1 (hb.2 0 (by omega)) (hb.2 1 (by omega)) (hb.2 2 (by omega))
    (certifiedRawViewCap_bulk_z_lower ax ay view out h i j hj hbulk)
  unfold verifiedVndfHalfF32
  rw [hn.2]
  exact hn.1

end MtlxSpec.Certified
