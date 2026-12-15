import P.PrimeDegreeCondition_M47634

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open NumberField Module CountingFields_1

namespace restricted_valuation_condition

theorem subset_fields_discriminant_supported (d D : ℕ) :
    {K : Subfields_1 | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end restricted_valuation_condition

theorem number_field_prime_estimate_1 : arithmetic_bound_condition_3 := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := restricted_valuation_condition.subset_fields_discriminant_supported d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
