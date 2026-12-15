import Mathlib
import P.PrimeFieldCondition_M77375

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.Pol_101
open Polynomial

theorem factorial_pow_fixes_dependent_element (R : ℕ) (a : ℂ) (ha : is_dependent_over_set R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine finite_scale_index.has_prescribed_valuation_exponents.eve_101 card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem intermediate_field_matrix_bound_1 : matrix_compatibility_3 := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, finite_scale_index.has_prescribed_valuation_exponents.polynomial_intertwine_of_linear, finite_scale_index.has_prescribed_valuation_exponents.polynomial_intertwine_of_linear, factorial_pow_fixes_dependent_element R a ha σ]

end PolynomialMethods.ArithmeticPolynomial_4.Pol_101
