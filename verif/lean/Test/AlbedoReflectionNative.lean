import MtlxSpec.AlbedoReflectionNative
import MtlxSpec.AlbedoReflectionHalf32
import MtlxSpec.AlbedoReflectionDirection32

open MtlxSpec.AlbedoTableCert
open MtlxSpec.Binary32 MtlxSpec.Certified

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

-- Prepared tangent bits from C sqrtf with contraction disabled.
example : reflectionHalfX32 (value 0x00000001) = value 0x3f800000 := by decide +kernel
example : reflectionHalfX32 (value 0x3f000000) = value 0x3f5db3d7 := by decide +kernel
example : reflectionHalfX32 (value 0x3f4ccccd) = value 0x3f199999 := by decide +kernel
example : reflectionHalfX32 (value 0x3f7fffff) = value 0x39b504f3 := by decide +kernel
example : reflectionHalfX32 (value 0x3f800000) = value 0x00000000 := by decide +kernel

-- At exact index match, the rounded subtraction loses c^2 for this
-- grazing incidence. The strict native calculation then returns one.
example : reflectionDielectricFresnel64 oneBits 0x30800000 = some oneBits := by
  decide +kernel

example : guardedReflectionDielectricFresnel64 oneBits 0x30800000 = some 0 := by
  decide +kernel

-- IEEE binary64 arithmetic followed by the saturated cast in the pinned C overlay.
example : saturatedReflection64 0x3f000000 0x3f19999a 0x00000000 0x3f4ccccd
    0x3f333333 0x3f200000 0x3d3f9d2b 0x3f800000 (5 / 4) = some 0x3c0c01a8 := by
  decide +kernel

example : saturatedReflection64 0x3f000000 0x3f800000 0x00000000 0x00000000
    0x00000001 0x00000001 0x3e8743f6 0x3f800000 (5 / 4) = some 0x7f7fffff := by
  decide +kernel

example : saturatedReflection64 0x30800000 0x00000000 0x00000000 0x3f800000
    0x3f800000 0x3f800000 0x3d5a2154 0x3f800000 (5 / 4) = some 0x5640b71c := by
  decide +kernel

example : saturatedReflection64 0x3f400000 0x3f000000 0x3f000000 0x3f3504f3
    0x3f000000 0x3f900000 0x3de58bf7 0x3f000000 (5 / 4) = some 0x3bff21d3 := by
  decide +kernel

example : saturatedReflection64 0x3f400000 0x3f000000 0x3f000000 0x3f3504f3
    0x3f000000 0x3f900000 0x3de58bf7 0x00000000 (5 / 4) = some 0x00000000 := by
  decide +kernel

-- The prepared path computes the tangent and the zero-extinction Fresnel.
example : saturatedDielectricReflection64 0x3f000000 0x3f4ccccd 0x3f333333 0x3f200000
    0x3f400000 0x3fc00000 0x3f800000 (5 / 4) = some 0x3c0c01ab := by
  decide +kernel

example : saturatedDielectricReflection64 0x3f000000 0x00000000 0x00000001 0x00000001
    0x3e800000 0x3fc00000 0x3f800000 (5 / 4) = some 0x7f7fffff := by
  decide +kernel

example : saturatedDielectricReflection64 0x30800000 0x3f800000 0x3f800000 0x3f800000
    0x3f800000 0x3fcccccd 0x3f800000 (5 / 4) = some 0x5640b71c := by
  decide +kernel

example : saturatedDielectricReflection64 0x3f400000 0x3f3504f3 0x3f000000 0x3f900000
    0x3f666666 0x40000000 0x3f000000 (5 / 4) = some 0x3bff21d4 := by
  decide +kernel

example : saturatedDielectricReflection64 0x3f400000 0x3f3504f3 0x3f000000 0x3f900000
    0x3f666666 0x40000000 0x00000000 (5 / 4) = some 0x00000000 := by
  decide +kernel

example : saturatedDielectricReflection64 0x3f000000 0x3f000000 0x3f19999a 0x3f000000
    0x3f000000 0x3f2aaaab 0x3f800000 (5 / 4) = some 0x3dcbb66c := by
  decide +kernel

-- Oriented vectors through the installed scale, using the pinned C overlay.
example : checkInstalledReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f5c8924, 0, 0x3f020000⟩ ⟨0x3f2953fd, 0, 0x3f400000⟩
    0x3f020000 0x3f2aaaab 0x3f800000 = some 0x3b70ff2e := by
  decide +kernel

example : checkInstalledReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f5db3d7, 0, 0x3f000000⟩ ⟨0x3f47d706, 0, 0x3f200000⟩
    0x3f000000 0x3fc00000 0x3f000000 = some 0x3ae746f5 := by
  decide +kernel

example : checkInstalledReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f800000, 0, 0x00000001⟩ ⟨0x3f800000, 0, 0x00000001⟩
    0x3f000000 0x3fcccccd 0x3f800000 = some 0x7f7fffff := by
  decide +kernel

-- Guarded overlay: active scale, uncaptured eta, and grazing fallback.
example : checkGuardedReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f5c8924, 0, 0x3f020000⟩ ⟨0x3f2953fd, 0, 0x3f400000⟩
    0x3f020000 0x3f2aaaab 0x3f800000 = some 0x3b70ff2e := by
  decide +kernel

example : checkGuardedReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f5db3d7, 0, 0x3f000000⟩ ⟨0x3f47d706, 0, 0x3f200000⟩
    0x3f000000 0x3f900000 0x3f800000 = some 0x399f2250 := by
  decide +kernel

example : checkGuardedReflection64 ⟨0, 0, 0x3f800000⟩
    ⟨0x3f800000, 0, 0x00000001⟩ ⟨0x3f800000, 0, 0x00000001⟩
    0x3f000000 0x3fcccccd 0x3f800000 = some 0x7f7fffff := by
  decide +kernel
