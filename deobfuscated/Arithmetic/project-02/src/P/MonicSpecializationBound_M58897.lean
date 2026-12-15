import P.ExistsAnalyticInverseAdd_M59825
import P.ExistsBaseElementOfEqualValue_M23492

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field

namespace ResidueFieldSpecialization
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : ResidueFieldSpecialization F K g)

private theorem mem_ratio_algebra_iff_homogeneous (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem linear_independent_residue_powers : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.transcendental_and_finite_dimensional.1))
  simpa [Function.comp_def] using this

theorem mem_adjoin_of_compatible_algebra_maps {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.mem_ratio_algebra_iff_homogeneous _ _).2 (mem_integral_span_of_mem_valuation_ring D.residue_zero_iff_valuation_small D.residue_mem_range_of_mem_range D.linear_independent_residue_powers
    (fun a h => (D.algebra_map_mem_of_abs_le_one a).1 h) ((D.mem_ratio_algebra_iff_homogeneous _ _).1 hf) hV)

theorem exists_scalar_same_valuation_of_mem_adjoin {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact exists_base_element_of_equal_value D.residue_zero_iff_valuation_small D.residue_mem_range_of_mem_range D.linear_independent_residue_powers ((D.mem_ratio_algebra_iff_homogeneous _ _).1 hf)

theorem monic_specialization_bound {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.exists_scalar_same_valuation_of_mem_adjoin hq
  have wed_100 : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.mem_adjoin_of_compatible_algebra_maps (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 wed_100.le), wed_100, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem reduction_mem_adjoin_range (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, wed_100, hp⟩ := D.monic_specialization_bound hx
  let Q : D.V := ⟨q, D.mem_of_mem_adjoin hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.residue_zero_iff_valuation_small Q).1 h).ne wed_100
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.residue_mem_adjoin_2 (Q * f)
    (D.mem_adjoin_of_compatible_algebra_maps hp (Q * f).2), _, D.residue_mem_adjoin_2 Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end ResidueFieldSpecialization

end w_arith.PolynomialLinearAlgebra_1.Field
