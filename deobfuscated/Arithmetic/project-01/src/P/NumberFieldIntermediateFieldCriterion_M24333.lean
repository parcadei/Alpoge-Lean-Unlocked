import P.RadicalModuleHypotheses_M20782
import P.ExistsNormalizedGenericPoint_M76942

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1

theorem number_field_intermediate_field_criterion_3 : uniform_bound_of_local_polynomial_conditions := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := SmoothHypersurfaces_1.NoetherianPrimeIdeals.exists_ring_model_of_galois_rat_func (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := mul_vec_eq_zero_of_det_ne_zero F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end ProjectiveVarieties_1
