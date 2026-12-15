import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.ExistsSubquotientOrderHom_M74613
import P.PadicAbelianVarietyCondition_M39862
import P.ValuationComparisonOfTranscendental_M62061
import P.EquivariantCoordinateAlgebra_M95339

namespace int_106.LocalFieldValuations

open coefficients_in_subfield
variable {p : ℕ} [Fact p.Prime]

theorem abs_norm_span_nat_cast (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem eventually_padic_integral_1 {M : Type} [Field M] [NumberField M] (z : M) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  obtain ⟨d, hd, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2
    (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  refine ⟨d.natAbs, fun q _ hq ι => ?_⟩
  have h1 : IsIntegral (Valued.v : Valuation (PadicAlgCl q) NNReal).integer (ι (d • z)) :=
    (map_isIntegral_int ι h).tower_top
  have h2 : ‖ι (d • z)‖₊ ≤ 1 := (Valuation.integer.integers _).mem_of_integral h1
  have h3 : ‖(d : PadicAlgCl q)‖ = 1 := by
    have : ‖(d.natAbs : PadicAlgCl q)‖ = 1 := by
      rw [abs_norm_span_nat_cast, Padic.norm_natCast_eq_one_iff]
      exact Nat.coprime_of_lt_prime (by simpa using hd) hq Fact.out
    rcases Int.natAbs_eq d with e | e <;> rw [e] <;> simpa using this
  have h4 : ‖ι (d • z)‖ ≤ 1 := h2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, h3, one_mul] at h4

theorem eventually_prime_field_condition {M : Type} [Field M] [NumberField M] {z : M} (hz : z ≠ 0) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → prime_field_element_condition q z := by
  obtain ⟨a, ha⟩ := eventually_padic_integral_1 z
  obtain ⟨b, hb⟩ := eventually_padic_integral_1 z⁻¹
  refine ⟨a + b, fun q _ hq ι => valuation_comparison_of_transcendental (ha q (by omega) ι) (hb q (by omega) ι) ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, norm_one]

end int_106.LocalFieldValuations
