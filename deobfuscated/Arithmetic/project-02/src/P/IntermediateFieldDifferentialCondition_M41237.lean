import P.ExistsGenericEvaluation_M32535
import P.ExistsFilteredSectionPair_M27785
import P.ResidueSpecializationOfCore_M04026

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem intermediate_field_differential_condition_4 : intermediate_derivation_bound := by
  intro cl admissible_polynomial_family_estimate fl measure_estimate_of_continuous_graph dg g k C hC hn hk
  obtain ⟨e, he⟩ := exists_filtered_section_pair cl hC
  have hA := admissible_polynomial_family_estimate.1 g C hC
  have weight_difference_bound : ∀ j, 2 * g ≤ j → j ∉ C.card_mul_error_le := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have h_monic_17 : ∀ j (hj : 2 * g ≤ j), laurent_series_condition j (e ⟨j, weight_difference_bound j hj⟩).1 := fun j hj => by
    simpa using laurent_condition_linear_combination cl hC e he hj (weight_difference_bound j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (h_monic_17 k (by omega)) (h_monic_17 (k + 1) (by omega))
  obtain ⟨a, ha⟩ := exists_generic_evaluation measure_estimate_of_continuous_graph e _ hb₀.residue_specialization_of_core ((Finset.range k).subtype (· ∉ C.card_mul_error_le))
    ⟨k, weight_difference_bound k (by omega)⟩
  have hφ := laurent_condition_linear_combination cl hC e he (by omega) (weight_difference_bound k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (h_monic_17 (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (subalgebra_bound_of_finite_codimension cl admissible_polynomial_family_estimate hC e he _ (rank_quotient_tensor_eval h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (subalgebra_bound_of_finite_codimension cl admissible_polynomial_family_estimate hC e he _ (rank_quotient_tensor_eval h₄) (by omega) (by omega)) β h

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
