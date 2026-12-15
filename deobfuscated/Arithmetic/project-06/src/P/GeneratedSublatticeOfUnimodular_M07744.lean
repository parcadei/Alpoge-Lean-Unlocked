import P.HilbertGrowthAndCardBound_M47030

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace hilbert_growth_prime_splitting_condition

theorem generated_sublattice_of_unimodular (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (e : ℕ) : A.B.toNormalizedMeasureAction.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (E.fin v).2) e e).2

theorem cast_binary_monomial_row_1 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    cast_int_matrix F (binary_monomial_row p e) = binary_monomial_row ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [binary_monomial_row, cast_int_matrix]

theorem cast_linear_form_mul_matrix (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    cast_int_matrix F (linear_form_mul_matrix α β e) = linear_form_mul_matrix (α : F) (β : F) e := by
  ext i j
  simp [linear_form_mul_matrix, cast_int_matrix]

theorem monomial_row_filtration_map (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ} (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.map_111 (j + 1) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (binary_monomial_row p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.map_111 j).map (cast_int_matrix A.F (linear_form_mul_matrix p.2 (-p.1) j)) := by
  have off : E.uniform_polynomial_criterion (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have wed_100 := hp.2 v
      simp only [Data_1.polynomial_expression_bound_map_of_monomials] at h wed_100
      exact wed_100 (by linear_combination -h)
  rw [cast_binary_monomial_row_1, binary_monomial_bound_of_ne_zero hp.1, cast_linear_form_mul_matrix, Int.cast_neg, ← E.pullback_degree_filtration_eq off j,
    int_102.Sub.map_inf_preimage_eq, inf_comm]

theorem fiber_step_eq (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {p : ℤ × ℤ} (hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.map_111 (j + 1)).map (cast_int_matrix A.F (binary_monomial_row p (j + 1))) =
      (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    show ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.arithmetic_compatibility_of_three_comparisons : ℝ) - j⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [show (E.arithmetic_compatibility_of_three_comparisons : ℝ) - j = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial hp, hidx, cast_binary_monomial_row_1]

theorem sum_log_local_error_le_lifting (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_matrix_error ℓ t S).toReal ≤ A.B.local_component_lifting t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end hilbert_growth_prime_splitting_condition

open hilbert_growth_prime_splitting_condition in
theorem prime_splitting_of_pairing_bound : ∀ (_ : arithmetic_prime_hypothesis) (_ : padic_weighted_pairing_bound), hilbert_growth_prime_splitting_condition := by
  intro hDiv h_loc_24266 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.map_111 j) hc (generated_sublattice_of_unimodular A E j)
  have tau := sum_log_local_error_le_lifting A (binary_monomial_row p (j + 1)) (generated_sublattice_of_unimodular A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_loc_24266 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [fiber_step_eq A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (affine_function_ratio E v p) * Real.log ℓ) *
      Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (affine_function_ratio E v p) *
        Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold hilbert_growth_and_card_bound MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels
  rw [monomial_row_filtration_map A E hp, fiber_step_eq A E hp]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
