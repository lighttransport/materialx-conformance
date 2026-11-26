import MtlxSpec.Extension.CapSliverMassKernel

/-!
Print the transitive axioms of the opt-in cap-sliver mass certificate.

These modules are intentionally absent from the `MtlxSpec` umbrella (building them
replays roughly eight hundred kernel-checked partition leaves), so `Audit/Axioms.lean`
cannot see their constants.  The companion gate `tests/cap_sliver_axioms.py` rejects
anything outside `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms MtlxSpec.Certified.CapSliverCertData.capSliver_mass_le
#print axioms MtlxSpec.Certified.sampling_energy_alpha015_capSliver_verified
#print axioms MtlxSpec.Certified.sampling_energy_alpha015_capSliver_factored
