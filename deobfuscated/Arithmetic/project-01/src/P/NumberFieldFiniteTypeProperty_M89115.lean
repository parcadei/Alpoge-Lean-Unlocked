import P.Value_M52103
import P.ExistsAbsoluteValueExtension_M66676
import P.ExistsCommutingLatticeUnit_M01596
import P.Constants_M91754
import P.JacobianCommonZero_M09799

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField CategoryTheory

theorem number_field_finite_type_property : arithmetic_geometry_hypothesis := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRing_1 w)) := by
    rw [localRing_1, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := exists_proper_flat_model c (localRing_1 w)
  obtain ⟨d, hd⟩ := h.exists_valuation_bound_of_proper_flat law
  obtain ⟨_, k⟩ := h.exists_group_pullback_iso hd
  exact ⟨Grp.mk G, h.proper, h.jacobian_common_zero (h.reduced_residue_pullback hπ law), k⟩

end NumberFieldEmbeddings_1
