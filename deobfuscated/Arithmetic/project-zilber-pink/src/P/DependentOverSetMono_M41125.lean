import Mathlib
import P.PrimeFieldCondition_M77375
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.Pol_101
open Polynomial

theorem dependent_over_set_mono_2 {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : is_dependent_over_set R z) : is_dependent_over_set R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem growth_base_le_higher (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem polynomial_prime_criterion_7 : prime_field_condition_15 := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := PolynomialMethods.K.box_parametrization_principle.exists_bounded_conjugate_fields R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, dependent_over_set_mono_2 (growth_base_le_higher R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, finite_scale_index.has_prescribed_valuation_exponents.polynomial_intertwine_of_linear σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end PolynomialMethods.ArithmeticPolynomial_4.Pol_101
