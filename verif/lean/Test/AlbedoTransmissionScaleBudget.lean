import MtlxSpec.AlbedoTransmissionScaleBudget
import MtlxSpec.AlbedoGuardedReserve

open MtlxSpec.AlbedoTableCert

-- Active compensation and the capped denominator exercise distinct branches.
example : (saturatedTransmissionScale 0x3f800000 (3 / 4)).bits = 0x3faa707d := by
  decide +kernel

example : (saturatedTransmissionScale 0x3f800000 (2047 / 2048)).bits = 0x3f800000 := by
  decide +kernel

-- Fallback preserves the signed zero and the smallest positive subnormal.
example : (saturatedTransmissionScale 0x80000000 1).bits = 0x80000000 := by
  decide +kernel

example : (saturatedTransmissionScale 0x00000001 1).bits = 0x00000001 := by
  decide +kernel

-- The maximum finite factor would overflow without the proposed cap.
example : (saturatedTransmissionScale 0x7f7fffff (1 / 2)).bits = 0x7f7fffff := by
  decide +kernel

-- The proposed attenuation applies only to the capped or fallback branch.
example : guardedNativeScale 1 = 1023 / 1024 := by decide +kernel
example : guardedNativeScale (2047 / 2048) = 1023 / 1024 := by decide +kernel
example : guardedNativeScale (3 / 4) = MtlxSpec.AlbedoTableLookup.binary64NativeScale (3 / 4) := by
  decide +kernel

-- Binary32 cast outputs from the guarded C arithmetic probe.
example : (saturatedGuardedTransmissionScale 0x3f800000 (3 / 4)).bits = 0x3faa707d := by
  decide +kernel
example : (saturatedGuardedTransmissionScale 0x3f800000 (2047 / 2048)).bits = 0x3f7fc000 := by
  decide +kernel
example : (saturatedGuardedTransmissionScale 0x3f800000 1).bits = 0x3f7fc000 := by
  decide +kernel
