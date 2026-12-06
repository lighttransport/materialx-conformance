import MtlxSpec.Ops
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD

/-!
# MaterialX texture modes

SPEC: MaterialX.StandardNodes.md L81 (lower-left image corner maps to UV (0,0)); L195-207

The spec gives coordinate-addressing rules and names the available filtering
modes, but does not define linear/cubic reconstruction kernels. This module
models the coordinate maps over exact rationals and records the implementation's
Catmull-Rom cubic reconstruction choice separately from the normative token.
-/
namespace MtlxSpec

/-- Apply a column-major 3×3 color matrix to RGB channels. The standard
MaterialX cmlib conversion graphs encode these coefficients as matrix33 values
and evaluate them with transformmatrix. -/
def colorMatrix3Apply {α : Type} [Semiring α] (matrix rgb : List α) : List α :=
  (List.range 3).map fun row =>
    (List.range 3).foldl (fun sum col =>
      sum + matrix.getD (col * 3 + row) 0 * rgb.getD col 0) 0

/-- Exact decimal-rational coefficients from cmlib's
NG_acescg_to_lin_rec709_color3 matrix. -/
def acescgToLinRec709Matrix : List ℚ :=
  [1705050992658/1000000000000, -130256417507/1000000000000,
   -24003356805/1000000000000, -621792120657/1000000000000,
   1140804736575/1000000000000, -128968976065/1000000000000,
   -83258872001/1000000000000, -10548319068/1000000000000,
   1152972332870/1000000000000]

/-- Exact decimal-rational coefficients from cmlib's
NG_lin_adobergb_to_lin_rec709_color3 matrix. Tiny residual coefficients are
retained from the source graph's decimal literals. -/
def linAdobeRGBToLinRec709Matrix : List ℚ :=
  [139835574/100000000, -250233861/1000000000000000000000000,
   277555756/10000000000000000000000000, -398355744/1000000000, 1,
   -429289893/10000000000, 0, 0, 104292899/100000000]

/-- Exact decimal-rational coefficients from cmlib's linear Display P3-to-linear
Rec.709 matrix. -/
def linearDisplayP3ToLinRec709Matrix : List ℚ :=
  [1224940176281/1000000000000, -4205695470969/100000000000000,
   -1963755459033/100000000000000, -2249401762806/10000000000000,
   1042056954710/1000000000000, -7863604555063/100000000000000,
   0, 0, 1098273600141/1000000000000]

/-- Exact decimal-rational coefficients from cmlib's linear ACES2065-1
(AP0)-to-linear Rec.709 matrix. -/
def linearAP0ToLinRec709Matrix : List ℚ :=
  [2521686186744/1000000000000, -276479914230/1000000000000,
   -15378064966/1000000000000, -1134130988240/1000000000000,
   1372719087668/1000000000000, -152975335867/1000000000000,
   -387555198504/1000000000000, -96239173438/1000000000000,
   1168353400830/1000000000000]

/-- Exact decimal-rational coefficients from cmlib's linear Rec.2020-to-linear
Rec.709 matrix. -/
def linearRec2020ToLinRec709Matrix : List ℚ :=
  [1660491002108/1000000000000, -124550474522/1000000000000,
   -18150763355/1000000000000, -587641138788/1000000000000,
   1132899897126/1000000000000, -100578898008/1000000000000,
   -72849863320/1000000000000, -8349422604/1000000000000,
   1118729661360/1000000000000]

/-- Exact decimal-rational coefficients from cmlib's CIE XYZ D65-to-linear
Rec.709 matrix. -/
def linearXYZD65ToLinRec709Matrix : List ℚ :=
  [3240969941905/1000000000000, -969243636281/1000000000000,
   55630079697/1000000000000, -1537383177570/1000000000000,
   1875967501508/1000000000000, -203976958889/1000000000000,
   -498610760293/1000000000000, 41555057407/1000000000000,
   1056971514243/1000000000000]

/-- Apply a cmlib matrix conversion to linear RGB channels. -/
def matrixColorToLinRec709 (matrix rgb : List ℚ) : List ℚ :=
  colorMatrix3Apply matrix rgb

noncomputable def linearDisplayP3ToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply (linearDisplayP3ToLinRec709Matrix.map fun c => (c : ℝ)) rgb

noncomputable def linearAP0ToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply (linearAP0ToLinRec709Matrix.map fun c => (c : ℝ)) rgb

noncomputable def linearRec2020ToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply (linearRec2020ToLinRec709Matrix.map fun c => (c : ℝ)) rgb

noncomputable def linearXYZD65ToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply (linearXYZD65ToLinRec709Matrix.map fun c => (c : ℝ)) rgb

/-- cmlib's color4 wrappers transform RGB and preserve alpha unchanged. -/
def colorMatrix3ApplyColor4 {α : Type} [Semiring α] (matrix rgba : List α) : List α :=
  colorMatrix3Apply matrix (rgba.take 3) ++ [rgba.getD 3 1]

theorem colorMatrix3Apply_length (matrix rgb : List ℚ) :
    (colorMatrix3Apply matrix rgb).length = 3 := by
  simp [colorMatrix3Apply]

theorem colorMatrix3ApplyColor4_alpha (matrix rgba : List ℚ) :
    (colorMatrix3ApplyColor4 matrix rgba).getD 3 1 = rgba.getD 3 1 := by
  simp [colorMatrix3ApplyColor4, colorMatrix3Apply]

/-- Per-channel gamma decoding used by the MaterialX cmlib curves. Negative
encoded values are first clamped to zero in the reference graphs. -/
noncomputable def gammaColorToLinear (gamma : ℝ) (rgb : List ℝ) : List ℝ :=
  rgb.map fun channel => Real.rpow (max 0 channel) gamma

theorem gammaColorToLinear_channel_nonneg (gamma channel : ℝ) :
    0 ≤ Real.rpow (max 0 channel) gamma := by
  apply Real.rpow_nonneg
  exact le_max_left 0 channel

/-- The color4 cmlib wrappers convert RGB and pass alpha through. -/
noncomputable def gammaColorToLinearColor4 (gamma : ℝ) (rgba : List ℝ) : List ℝ :=
  gammaColorToLinear gamma [rgba.getD 0 0, rgba.getD 1 0, rgba.getD 2 0] ++
    [rgba.getD 3 1]

theorem gammaColorToLinearColor4_alpha (gamma : ℝ) (rgba : List ℝ) :
    (gammaColorToLinearColor4 gamma rgba).getD 3 1 = rgba.getD 3 1 := by
  unfold gammaColorToLinearColor4
  rw [List.getD_append_right _ _ _ _ (by simp [gammaColorToLinear])]
  simp [gammaColorToLinear]

/-- Rec.709 encoded curves and AP1/AdobeRGB encoded-to-linear conversions from
the corresponding MaterialX cmlib graphs. Their exponents and matrix values
are implementation data from the reference graph. -/
noncomputable def g18Rec709ToLinear (rgb : List ℝ) : List ℝ :=
  gammaColorToLinear (9 / 5) rgb

noncomputable def g22Rec709ToLinear (rgb : List ℝ) : List ℝ :=
  gammaColorToLinear (11 / 5) rgb

noncomputable def rec709DisplayToLinear (rgb : List ℝ) : List ℝ :=
  gammaColorToLinear (12 / 5) rgb

/-- Reference graph `cmlib_ng.mtlx`: cmlib `rec709_display` decodes `pow(max(in, 0), 2.4)`: negative
encoded values clamp to zero rather than mirroring (as a signed gamma would). -/
theorem rec709DisplayToLinear_nonpos (c : ℝ) (h : c ≤ 0) :
    rec709DisplayToLinear [c] = [0] := by
  simp [rec709DisplayToLinear, gammaColorToLinear, max_eq_left h,
    Real.zero_rpow (by norm_num : (12 / 5 : ℝ) ≠ 0)]

theorem rec709DisplayToLinear_one : rec709DisplayToLinear [1] = [1] := by
  simp [rec709DisplayToLinear, gammaColorToLinear]

noncomputable def g22Ap1ToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply
    (acescgToLinRec709Matrix.map fun coefficient => (coefficient : ℝ))
    (gammaColorToLinear (11 / 5) rgb)

noncomputable def adobeRGBToLinRec709 (rgb : List ℝ) : List ℝ :=
  colorMatrix3Apply
    (linAdobeRGBToLinRec709Matrix.map fun coefficient => (coefficient : ℝ))
    (gammaColorToLinear (563 / 256) rgb)

/-- SPEC: MaterialX.Specification.md L346, L351-368. Channel transfer for the
legacy `srgb_texture` color space into linear Rec.709. The transfer curve is
the standard sRGB piecewise power law; LightRT uses the same constants in
`srgb_to_linear_f`. -/
noncomputable def srgbTextureToLinear (x : ℝ) : ℝ :=
  if x ≤ (809 / 20000 : ℝ) then x / (323 / 25 : ℝ)
  else Real.rpow ((x + 11 / 200) / (211 / 200)) (12 / 5 : ℝ)

theorem srgbTextureToLinear_linearBranch (x : ℝ) (h : x ≤ (809 / 20000 : ℝ)) :
    srgbTextureToLinear x = x / (323 / 25 : ℝ) := by
  simp [srgbTextureToLinear, h]

theorem srgbTextureToLinear_powerBranch (x : ℝ) (h : (809 / 20000 : ℝ) < x) :
    srgbTextureToLinear x = Real.rpow ((x + 11 / 200) / (211 / 200)) (12 / 5 : ℝ) := by
  simp [srgbTextureToLinear, not_le_of_gt h]

theorem srgbTextureToLinear_zero : srgbTextureToLinear 0 = 0 := by
  norm_num [srgbTextureToLinear]

theorem srgbTextureToLinear_one : srgbTextureToLinear 1 = 1 := by
  have h : ¬ (1 : ℝ) ≤ (809 / 20000 : ℝ) := by norm_num
  have hbase : ((1 + 11 / 200 : ℝ) / (211 / 200 : ℝ)) = 1 := by norm_num
  simp [srgbTextureToLinear, h, hbase]

theorem srgbTextureToLinear_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ srgbTextureToLinear x := by
  by_cases h : x ≤ (809 / 20000 : ℝ)
  · simp [srgbTextureToLinear, h]
    positivity
  · simp [srgbTextureToLinear, h]
    apply Real.rpow_nonneg
    positivity

theorem srgbTextureToLinear_le_one {x : ℝ} (hx1 : x ≤ 1) :
    srgbTextureToLinear x ≤ 1 := by
  by_cases h : x ≤ (809 / 20000 : ℝ)
  · simp [srgbTextureToLinear, h]
    have hden : 0 < (323 / 25 : ℝ) := by norm_num
    rw [div_le_iff₀ hden]
    nlinarith
  · simp [srgbTextureToLinear, h]
    have hlow : (809 / 20000 : ℝ) < x := lt_of_not_ge h
    let base : ℝ := (x + 11 / 200) / (211 / 200)
    have hbase0 : 0 ≤ base := by
      dsimp [base]
      positivity
    have hbase1 : base ≤ 1 := by
      dsimp [base]
      have hden : 0 < (211 / 200 : ℝ) := by norm_num
      rw [div_le_iff₀ hden]
      nlinarith
    have hexp : 0 ≤ (12 / 5 : ℝ) := by norm_num
    calc
      Real.rpow base (12 / 5 : ℝ) ≤ Real.rpow 1 (12 / 5 : ℝ) :=
        Real.rpow_le_rpow hbase0 hbase1 hexp
      _ = 1 := by simp

/-- Inverse sRGB transfer from linear Rec.709, including the input clamp used
by LightRT's `linear_to_srgb_f`. -/
noncomputable def linearToSrgbTexture (x : ℝ) : ℝ :=
  let c := max 0 (min 1 x)
  if c ≤ (7827 / 2500000 : ℝ) then c * (323 / 25 : ℝ)
  else (211 / 200 : ℝ) * Real.rpow c (5 / 12 : ℝ) - (11 / 200 : ℝ)

theorem linearToSrgbTexture_linearBranch (x : ℝ)
    (h : max 0 (min 1 x) ≤ (7827 / 2500000 : ℝ)) :
    linearToSrgbTexture x = max 0 (min 1 x) * (323 / 25 : ℝ) := by
  simp [linearToSrgbTexture, h]

theorem linearToSrgbTexture_powerBranch (x : ℝ)
    (h : (7827 / 2500000 : ℝ) < max 0 (min 1 x)) :
    linearToSrgbTexture x =
      (211 / 200 : ℝ) * Real.rpow (max 0 (min 1 x)) (5 / 12 : ℝ) - (11 / 200 : ℝ) := by
  simp [linearToSrgbTexture, not_le_of_gt h]

theorem linearToSrgbTexture_zero : linearToSrgbTexture 0 = 0 := by
  norm_num [linearToSrgbTexture]

theorem linearToSrgbTexture_one : linearToSrgbTexture 1 = 1 := by
  have h : ¬ (1 : ℝ) ≤ (7827 / 2500000 : ℝ) := by norm_num
  simp [linearToSrgbTexture, h]
  norm_num

theorem clampedLinearChannel_bounds (x : ℝ) :
    0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

inductive TextureAddressMode where
  | constant
  | clamp
  | periodic
  | mirror
  deriving DecidableEq, Repr

/-- SPEC: MaterialX.StandardNodes.md L205-207.
SPEC-ISSUE: LEAN-501 — `cubic` is allowed but its reconstruction kernel is undefined. -/
inductive TextureFilter where
  | closest
  | linear
  | cubic
  deriving DecidableEq, Repr

/-- SPEC: MaterialX.StandardNodes.md L195-203. -/
def addressTextureCoordinate (mode : TextureAddressMode) (u : ℚ) : Option ℚ :=
  match mode with
  | .constant => if 0 ≤ u ∧ u ≤ 1 then some u else none
  | .clamp => some (min 1 (max 0 u))
  | .periodic => some (u - (⌊u⌋ : ℤ))
  | .mirror =>
      let q := u - 2 * (⌊u / 2⌋ : ℤ)
      some (if q ≤ 1 then q else 2 - q)

/-- SPEC: MaterialX.StandardNodes.md L205-207. `cubic`'s kernel is unspecified;
the renderer selects Catmull-Rom cubic convolution as its implementation kernel. -/
def textureFilter (filter : TextureFilter) : TextureFilter := filter

/-- Catmull-Rom cubic-convolution weight with parameter a = -1/2. This is an
implementation choice because MaterialX specifies the `cubic` token but not
its kernel. -/
def catmullRomWeight (x : ℚ) : ℚ :=
  let a := abs x
  if a < 1 then 3 / 2 * a ^ 3 - 5 / 2 * a ^ 2 + 1
  else if a < 2 then -1 / 2 * a ^ 3 + 5 / 2 * a ^ 2 - 4 * a + 2
  else 0

/-- Resolve a discrete texel index. Constant mode clamps filter taps at an
in-range image edge; callers return the authored node default when the input
UV itself lies outside the unit square. -/
def addressTexelIndex (mode : TextureAddressMode) (count : Nat) (i : ℤ) : Option Nat :=
  if count == 0 then none else
  let n : ℤ := count
  match mode with
  | .constant | .clamp => some (Int.toNat (min (n - 1) (max 0 i)))
  | .periodic => some (Int.toNat (Int.emod i n))
  | .mirror =>
      let period := 2 * n
      let p := Int.emod i period
      some (Int.toNat (if p < n then p else period - 1 - p))

/-- Nearest-neighbor sampling over equally spaced texel cells. Constant-mode
out-of-domain UVs are handled by the image node before this sampler is called. -/
def sampleClosest1D (samples : List ℚ) (u : ℚ) (mode : TextureAddressMode) : Option ℚ := do
  if samples.isEmpty then none else
  let index := ⌊u * samples.length⌋
  let addressed ← addressTexelIndex mode samples.length index
  samples[addressed]?

/-- Bilinear-axis linear reconstruction over equally spaced texel centers. -/
def sampleLinear1D (samples : List ℚ) (u : ℚ) (mode : TextureAddressMode) : Option ℚ := do
  if samples.isEmpty then none else
  let position := u * samples.length - 1 / 2
  let base := ⌊position⌋
  let t := position - (base : ℤ)
  let i0 ← addressTexelIndex mode samples.length base
  let i1 ← addressTexelIndex mode samples.length (base + 1)
  let v0 ← samples[i0]?
  let v1 ← samples[i1]?
  pure (v0 * (1 - t) + v1 * t)

/-- One-dimensional Catmull-Rom reconstruction over equally spaced texel
centers. `u` is normalized to the image width; constant-mode out-of-domain UVs
are handled by the image node before this sampler is called. -/
def sampleCubic1D (samples : List ℚ) (u : ℚ) (mode : TextureAddressMode) : Option ℚ := do
  if samples.isEmpty then none else
  let position := u * samples.length - 1 / 2
  let base := ⌊position⌋
  let t := position - (base : ℤ)
  let taps : List (ℤ × ℚ) :=
    [(base - 1, catmullRomWeight (1 + t)),
     (base, catmullRomWeight t),
     (base + 1, catmullRomWeight (1 - t)),
     (base + 2, catmullRomWeight (2 - t))]
  let values ← taps.mapM fun (i, weight) => do
    let index ← addressTexelIndex mode samples.length i
    let value ← samples[index]?
    pure (weight * value)
  pure (values.foldl (· + ·) 0)

/-- Select the reconstruction kernel used for one normalized texture axis. The
Catmull–Rom branch is the renderer choice recorded by `LEAN-501`. -/
def sampleTextureAxis (filter : TextureFilter) (samples : List ℚ) (u : ℚ)
    (mode : TextureAddressMode) : Option ℚ :=
  match filter with
  | .closest => sampleClosest1D samples u mode
  | .linear => sampleLinear1D samples u mode
  | .cubic => sampleCubic1D samples u mode

/-- Sample a rectangular image whose rows are stored from top to bottom. The
MaterialX coordinate origin is lower-left, so image row coordinates use `1-v`.
Constant mode returns `none` when either input coordinate is outside [0,1];
the image node then supplies its authored default. -/
def sampleImage2D (rows : List (List ℚ)) (u v : ℚ)
    (uMode vMode : TextureAddressMode) (filter : TextureFilter) : Option ℚ := do
  if rows.isEmpty then none else
  let some first := rows.head? | none
  let width := first.length
  if width == 0 || rows.any (fun row => row.length != width) then none else
  if (uMode == .constant && (u < 0 || 1 < u)) ||
     (vMode == .constant && (v < 0 || 1 < v)) then none else
  let rowSamples ← rows.mapM fun row => sampleTextureAxis filter row u uMode
  sampleTextureAxis filter rowSamples (1 - v) vMode

/-- Subpixel offsets for LightRT's bounded derivative footprint integration.
They are the centers of four equal bins over `[-1/2, 1/2]`. -/
def textureFootprintOffsets : List ℚ := [-3 / 8, -1 / 8, 1 / 8, 3 / 8]

/-- Sample one UV while retaining the renderer's edge-tap behavior. Constant
addressing rejects an out-of-range center in the caller, but filter taps at an
in-range edge are clamped by `addressTexelIndex`. -/
def sampleImage2DAtFootprint (rows : List (List ℚ)) (u v : ℚ)
    (uMode vMode : TextureAddressMode) (filter : TextureFilter) : Option ℚ := do
  if rows.isEmpty then none else
  let some first := rows.head? | none
  let width := first.length
  if width == 0 || rows.any (fun row => row.length != width) then none else
  let rowSamples ← rows.mapM fun row => sampleTextureAxis filter row u uMode
  sampleTextureAxis filter rowSamples (1 - v) vMode

/-- Derivative-aware image sampling as implemented by LightRT's CPU texture
path. The footprint span is the largest absolute UV derivative on each axis.
If both spans cover at most one texel, the chosen point filter is used; wider
footprints are integrated with the renderer's fixed 4×4 center grid. This is
bounded supersampling, not mipmap selection. -/
def sampleImage2DGrad (rows : List (List ℚ)) (u v duDx dvDx duDy dvDy : ℚ)
    (uMode vMode : TextureAddressMode) (filter : TextureFilter) : Option ℚ := do
  if rows.isEmpty then none else
  let some first := rows.head? | none
  let width := first.length
  let height := rows.length
  if width == 0 || rows.any (fun row => row.length != width) then none else
  if (uMode == .constant && (u < 0 || 1 < u)) ||
     (vMode == .constant && (v < 0 || 1 < v)) then none else
  let spanU := max |duDx| |duDy|
  let spanV := max |dvDx| |dvDy|
  if spanU * width ≤ 1 && spanV * height ≤ 1 then
    sampleImage2DAtFootprint rows u v uMode vMode filter
  else
    let samples ← (textureFootprintOffsets.flatMap fun oy =>
      textureFootprintOffsets.map fun ox =>
        (u + ox * duDx + oy * duDy, v + ox * dvDx + oy * dvDy)).mapM
        fun (su, sv) => sampleImage2DAtFootprint rows su sv uMode vMode filter
    pure (samples.sum / samples.length)


/-- SPEC: MaterialX.StandardNodes.md L105-124. The 1.39 `NG_tiledimage_*`
reference graphs transform coordinates as `(texcoord * uvtiling - uvoffset) /
realworldimagesize * realworldtilesize` before sampling with periodic address
modes. A zero image dimension has no usable coordinate and returns `none`. -/
def tiledImageCoordinates (uv uvtiling uvOffset imageSize tileSize : ℚ × ℚ) :
    Option (ℚ × ℚ) := do
  if imageSize.1 == 0 || imageSize.2 == 0 then none else
  pure (((uv.1 * uvtiling.1 - uvOffset.1) / imageSize.1 * tileSize.1,
         (uv.2 * uvtiling.2 - uvOffset.2) / imageSize.2 * tileSize.2))

/-- Mipmap dimension rounding is an implementation choice. MaterialX does not
specify a mip pyramid; these modes mirror the common round-down/round-up
dimension policies used by image and texture containers. -/
inductive TextureMipRounding where
  | roundDown
  | roundUp
  deriving DecidableEq, Repr

/-- One mip dimension step, clamped to one texel. -/
def textureMipHalf (rounding : TextureMipRounding) (dimension : Nat) : Nat :=
  max 1 (match rounding with
    | .roundDown => dimension / 2
    | .roundUp => (dimension + 1) / 2)

theorem textureMipHalf_pos (rounding : TextureMipRounding) (dimension : Nat) :
    0 < textureMipHalf rounding dimension := by
  unfold textureMipHalf
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)

theorem textureMipHalf_le_self {rounding : TextureMipRounding} {dimension : Nat}
    (hDimension : 1 ≤ dimension) : textureMipHalf rounding dimension ≤ dimension := by
  cases rounding <;> simp [textureMipHalf] <;> omega

theorem textureMipHalf_lt_self {rounding : TextureMipRounding} {dimension : Nat}
    (hDimension : 2 ≤ dimension) : textureMipHalf rounding dimension < dimension := by
  cases rounding <;> simp [textureMipHalf] <;> omega

/-- Dimension at mip level `level`; level zero is the original size. -/
def textureMipLevelSize (rounding : TextureMipRounding) (dimension : Nat) :
    Nat → Nat
  | 0 => dimension
  | level + 1 => textureMipHalf rounding (textureMipLevelSize rounding dimension level)

theorem textureMipLevelSize_pos {rounding : TextureMipRounding} {dimension : Nat}
    (hDimension : 1 ≤ dimension) (level : Nat) :
    0 < textureMipLevelSize rounding dimension level := by
  induction level with
  | zero => simp [textureMipLevelSize]; omega
  | succ level ih =>
    simp only [textureMipLevelSize]
    exact textureMipHalf_pos rounding _

/-- Bounded recursive count of levels, including the original level and the
terminal 1×1 level. The `dimension + 1` fuel bound is sufficient because each
step above one strictly decreases the dimension. -/
def textureMipLevelsAux (rounding : TextureMipRounding) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, dimension =>
    if dimension ≤ 1 then 1
    else 1 + textureMipLevelsAux rounding fuel (textureMipHalf rounding dimension)

/-- Mip-level count for one positive dimension. Zero is conservatively assigned
one level, though zero-sized images are rejected by the image sampler. -/
def textureMipLevels (rounding : TextureMipRounding) (dimension : Nat) : Nat :=
  textureMipLevelsAux rounding (dimension + 1) dimension

theorem textureMipLevelsAux_pos (rounding : TextureMipRounding) (fuel dimension : Nat) :
    0 < textureMipLevelsAux rounding fuel dimension := by
  induction fuel generalizing dimension with
  | zero => simp [textureMipLevelsAux]
  | succ fuel ih =>
    simp only [textureMipLevelsAux]
    split
    · omega
    · have h := ih (textureMipHalf rounding dimension)
      omega

theorem textureMipLevels_pos (rounding : TextureMipRounding) (dimension : Nat) :
    0 < textureMipLevels rounding dimension :=
  textureMipLevelsAux_pos rounding (dimension + 1) dimension

/-- Mipmap level count for a rectangular texture: follow the longer dimension
until it reaches one. -/
def textureMipMapLevelCount (rounding : TextureMipRounding) (width height : Nat) : Nat :=
  max (textureMipLevels rounding width) (textureMipLevels rounding height)

theorem textureMipMapLevelCount_pos (rounding : TextureMipRounding) (width height : Nat) :
    0 < textureMipMapLevelCount rounding width height :=
  Nat.lt_of_lt_of_le (textureMipLevels_pos rounding width) (Nat.le_max_left ..)

/-- A scalar texture image stored top row first, matching `sampleImage2D`. -/
abbrev TextureMipImage := List (List ℚ)

def textureMipWidth (image : TextureMipImage) : Nat :=
  (image.head?).map List.length |>.getD 0

def textureMipHeight (image : TextureMipImage) : Nat := image.length

/-- Average the 2×2 source footprint for a destination texel. Coordinates past
an odd edge clamp to its last texel, matching the round-up implementation policy. -/
def textureMipBoxTexel (image : TextureMipImage) (x y : Nat) : ℚ := Id.run do
  let width := textureMipWidth image
  let height := textureMipHeight image
  if width == 0 || height == 0 then return 0
  let x0 := min (2 * x) (width - 1)
  let x1 := min (2 * x + 1) (width - 1)
  let y0 := min (2 * y) (height - 1)
  let y1 := min (2 * y + 1) (height - 1)
  let a := (image.getD y0 []).getD x0 0
  let b := (image.getD y0 []).getD x1 0
  let c := (image.getD y1 []).getD x0 0
  let d := (image.getD y1 []).getD x1 0
  return (a + b + c + d) / 4

/-- One box-filtered mip level. Round-down drops an unmatched odd edge;
round-up retains it by repeating the edge texel in the final filter footprint. -/
def textureMipDownsample (rounding : TextureMipRounding)
    (image : TextureMipImage) : TextureMipImage := Id.run do
  let width := textureMipWidth image
  let height := textureMipHeight image
  if width == 0 || height == 0 || image.any (fun row => row.length != width) then
    return []
  let nextWidth := textureMipHalf rounding width
  let nextHeight := textureMipHalf rounding height
  return (List.range nextHeight).map fun y =>
    (List.range nextWidth).map fun x => textureMipBoxTexel image x y

/-- Bounded mip-pyramid construction through the terminal 1×1 image. -/
def textureMipPyramidAux (rounding : TextureMipRounding) :
    Nat → TextureMipImage → List TextureMipImage
  | 0, image => [image]
  | fuel + 1, image =>
    let width := textureMipWidth image
    let height := textureMipHeight image
    if width == 0 || height == 0 || image.any (fun row => row.length != width) ||
        (width ≤ 1 && height ≤ 1) then [image]
    else image :: textureMipPyramidAux rounding fuel (textureMipDownsample rounding image)

def textureMipPyramid (rounding : TextureMipRounding)
    (image : TextureMipImage) : List TextureMipImage :=
  textureMipPyramidAux rounding (max (textureMipWidth image) (textureMipHeight image) + 1) image

/-- Trilinearly sample a mip pyramid at an explicit continuous LOD. The LOD is
clamped to the available chain; each level uses the chosen 2D point filter. -/
def sampleTextureMipPyramid (levels : List TextureMipImage) (u v lod : ℚ)
    (uMode vMode : TextureAddressMode) (filter : TextureFilter) : Option ℚ := do
  if levels.isEmpty then none else
  let maxLevel : ℚ := (levels.length - 1 : Nat)
  let boundedLod := max 0 (min maxLevel lod)
  let low := boundedLod.floor.toNat
  let high := min (low + 1) (levels.length - 1)
  let blend := boundedLod - (low : ℚ)
  let lowImage ← levels[low]?
  let highImage ← levels[high]?
  let lowValue ← sampleImage2D lowImage u v uMode vMode filter
  let highValue ← sampleImage2D highImage u v uMode vMode filter
  pure ((1 - blend) * lowValue + blend * highValue)

theorem catmullRom_center (h : 0 ≤ (x : ℚ)) (h' : x < 1) :
    catmullRomWeight x = 3 / 2 * x ^ 3 - 5 / 2 * x ^ 2 + 1 := by
  simp [catmullRomWeight, abs_of_nonneg h, h']

theorem catmullRom_support (x : ℚ) (h : 2 ≤ abs x) : catmullRomWeight x = 0 := by
  have h1 : ¬ abs x < 1 := by linarith
  have h2 : ¬ abs x < 2 := not_lt.mpr h
  simp [catmullRomWeight, h1, h2]

theorem constantAddress_inside (u : ℚ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    addressTextureCoordinate .constant u = some u := by
  simp [addressTextureCoordinate, h0, h1]

theorem constantAddress_outside_low (u : ℚ) (h : u < 0) :
    addressTextureCoordinate .constant u = none := by
  simp [addressTextureCoordinate, not_le_of_gt h]

theorem constantAddress_outside_high (u : ℚ) (h : 1 < u) :
    addressTextureCoordinate .constant u = none := by
  simp [addressTextureCoordinate, not_le_of_gt h]

theorem clampAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .clamp u = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  refine ⟨min 1 (max 0 u), rfl, ?_, min_le_left _ _⟩
  exact le_min (by norm_num) (le_max_left _ _)

/-- SPEC: MaterialX.StandardNodes.md L195-203. Clamping is idempotent. -/
theorem clampAddress_idempotent (u v : ℚ)
    (h : addressTextureCoordinate .clamp u = some v) :
    addressTextureCoordinate .clamp v = some v := by
  obtain ⟨w, hw, hw0, hw1⟩ := clampAddress_bounds u
  have hv : v = w := Option.some.inj (h.symm.trans hw)
  subst v
  simp [addressTextureCoordinate, max_eq_right hw0, min_eq_right hw1]

theorem periodicAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .periodic u = some v ∧ 0 ≤ v ∧ v < 1 := by
  let v := u - (⌊u⌋ : ℤ)
  have h0 : ((⌊u⌋ : ℤ) : ℚ) ≤ u := Int.floor_le _
  have h1 : u < ((⌊u⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
  refine ⟨v, rfl, ?_, ?_⟩
  · change 0 ≤ u - ((⌊u⌋ : ℤ) : ℚ)
    linarith
  · change u - ((⌊u⌋ : ℤ) : ℚ) < 1
    linarith

theorem mirrorAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .mirror u = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  let n := (⌊u / 2⌋ : ℤ)
  let q := u - 2 * n
  have h0 : (n : ℚ) ≤ u / 2 := Int.floor_le _
  have h1 : u / 2 < (n : ℚ) + 1 := Int.lt_floor_add_one _
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq2 : q < 2 := by dsimp [q]; linarith
  by_cases hq1 : q ≤ 1
  · refine ⟨q, ?_, hq0, hq1⟩
    simp [addressTextureCoordinate, n, q, hq1]
  · have hq1' : 1 < q := lt_of_not_ge hq1
    refine ⟨2 - q, ?_, ?_, ?_⟩
    · simp [addressTextureCoordinate, n, q, not_le_of_gt hq1']
    · linarith
    · linarith

end MtlxSpec
