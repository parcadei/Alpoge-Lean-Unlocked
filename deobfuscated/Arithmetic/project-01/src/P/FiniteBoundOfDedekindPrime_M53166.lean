import P.FiniteRelationWitnesses_M99403
import P.ExistsExponentialCountingParameters_M75911

set_option autoImplicit false
namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem finite_bound_of_dedekind_prime : polynomial_size_dedekind_prime_condition → bounded_log_height_finset_cover := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := ArithmeticIntegers.exists_exponential_counting_parameters hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := ArithmeticIntegers.lie_102 K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, exi_122, evr_100, blm_100⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, exi_122, evr_100.trans e, blm_100⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end SmoothHypersurfaces_1.EffectiveForm_1
