import P.EqValuationInteger_M92739
import P.ExistsAnalyticInverseAdd_M59825

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem map_ne_zero_iff_is_unit {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace ResidueFieldSpecialization
variable (D : ResidueFieldSpecialization F K g)

instance discrete_valuation_ring_of_place : IsDiscreteValuationRing D.O := is_discrete_valuation_ring fun a => (D.mem a).1

instance monic_irreducible_fraction_field_criterion : IsFractionRing D.O F := fraction_ring_of_integers fun a => (D.mem a).1

theorem is_unit_iff_finite_place_eq_one (a : D.O) : IsUnit a ↔ D.w a = 1 := by
  have ha := (D.mem a).1.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : D.w a * D.w b = 1 := by rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    have hb1 := (D.mem b).1.1 b.2
    nlinarith [apply_nonneg D.w (a : F), apply_nonneg D.w (b : F)]
  · intro h
    have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨(a : F)⁻¹, (D.mem _).1.2 (by rw [map_inv₀, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

def const : D.O →+* D.V :=
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.algebra_map_mem_of_abs_le_one a).2 a.2

@[simp] theorem coe_algebra_map_generated (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.valuation_specialization_of_injective.choose

theorem residue_map_surjective_1 : Function.Surjective D.τ := D.valuation_specialization_of_injective.choose_spec.1

theorem residue_const_eq (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.valuation_specialization_of_injective.choose_spec.2 a _ rfl).symm

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
