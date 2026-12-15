import P.BoundedMultiIndices_M82585
import P.FinprodLeOne_M04040

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open NumberField Height MvPolynomial Module

namespace log_height_of_scaled_coordinate_powers

theorem degree_of_mem_bounded_multi_indices {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ bounded_multi_indices q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem sum_abs_coeff_monomial_one_le {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem monomial_height_bound_eq_one (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : bounded_multi_indices q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := w_arith.V.Bounded_1.mul_height_bound_map_int (F := F)
    (fun μ : bounded_multi_indices q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => sum_abs_coeff_monomial_one_le μ.1
  simpa [map_monomial] using h

end log_height_of_scaled_coordinate_powers

theorem intermediate_polynomial_condition_9 : log_height_of_scaled_coordinate_powers := by
  intro F _ _ q D x
  have hhom : ∀ μ : bounded_multi_indices q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (log_height_of_scaled_coordinate_powers.degree_of_mem_bounded_multi_indices μ.2)
  have key := logHeight_eval_le hhom x
  rw [log_height_of_scaled_coordinate_powers.monomial_height_bound_eq_one, Real.log_one, zero_add] at key
  exact key

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
