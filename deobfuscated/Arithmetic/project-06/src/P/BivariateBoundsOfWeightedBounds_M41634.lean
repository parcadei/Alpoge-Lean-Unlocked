import P.NonnegOfInvariantApproximation_M74363
import P.WeightedLogarithmicDegreeBound_M12005
import P.FgAdjoinAndIsTranscendenceBasis_M48609
import P.FgAdjoinAndIsTranscendenceBasis_M44545
import P.HouseDetLe_M90761
import P.CoeffTransformEqDerivative_M89004
import P.CoeffDegreeLeWeightedDegree_M67484

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial number_field_polynomial_hypothesis_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace irreducible_reduction_exception_bound

theorem bivariate_bounds_of_weighted_bounds {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : ValuativeRankOneBounds a N G) : D.bivariate_polynomial_bounds N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem differential_height_of_rank_one_bounds {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : ValuativeRankOneBounds a N G) : D.DifferentialHeightData a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have nonnegative_scale_3 : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem polynomial_degree_bound_le_pow {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.logarithmic_degree_bound_parameter a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_le_1960 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h_le_6977 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h_loc_14722 : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.degree_cutoff_2 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.degree_cutoff_2 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.polynomial_coefficient_bound_5 a N ≤ 11 * (a * N ^ 2) := by
    unfold D.polynomial_coefficient_bound_5; rw [e1]; nlinarith
  have h_loc_1176 : D.degree_growth_bound_7 a N ≤ 4 * (a * N ^ 2) := by
    unfold D.degree_growth_bound_7; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have h_le_2916 : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_le_2435 : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.logarithmic_degree_bound_parameter a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.polynomial_coefficient_bound_5 a N) *
          (D.degree_cutoff_2 a N + (3 * N + 1) * (3 * a * N + 1) + D.polynomial_coefficient_bound_5 a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.degree_growth_bound_7 a N) *
          (D.degree_cutoff_2 a N + (2 * N + 1) * (2 * a * N + 1) + D.degree_growth_bound_7 a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end irreducible_reduction_exception_bound

open irreducible_reduction_exception_bound in
theorem dedekind_arithmetic_criterion_1 : irreducible_reduction_exception_bound := by
  have h0 := D.polynomial_field_ring_result
  have hp := D.polynomial_field_result
  intro a N d F _ _ rational_matrix_algebra_extension_condition Λ hd ha hN h_ne_zero_631 hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg_of_invariant_approximation
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.degree_cutoff_2 a N := Nat.succ_le_of_lt (by unfold D.degree_cutoff_2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.degree_cutoff_2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.degree_cutoff_2 a N); linarith
  have h_ne_zero_111 : D.to_iterated_polynomial (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) = rational_matrix_algebra_extension_condition := to_iterated_homogeneous_substitution h_ne_zero_631.deg.le h_ne_zero_631.wt
  obtain ⟨h_arg_9349, h_arg_2953⟩ := D.number_field_polynomial_bound_holds_7 a N F (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) Λ hΛ (weighted_monic_of_rank_one_bounds h_ne_zero_631) (hB.exists_homogeneous_substitution a N)
  rw [h_ne_zero_111] at h_arg_9349 h_arg_2953
  obtain ⟨h_arg_1867, h_le_6110, h_arg_7948, h_arg_9307⟩ := D.arithmetic_polynomial_condition_holds_14 d F hd _ _ (D.bivariate_coefficient_matrix a N rational_matrix_algebra_extension_condition) _ hl h_arg_9349
  obtain ⟨MultivariatePolynomialRelations, h_arg_5231, h_arg_7690, h_arg_12604⟩ := D.arithmetic_polynomial_condition_holds_14 d F hd _ _ (D.bivariate_coefficient_matrix_1 a N rational_matrix_algebra_extension_condition) _ hl h_arg_2953
  have h_loc_23403 := h_ne_zero_631.map (algebraMap (𝓞 F) F)
  obtain ⟨h_arg_5475, h_arg_9501⟩ := h0 D.field_independence_property F N (up rational_matrix_algebra_extension_condition) h_loc_23403.monic h_loc_23403.deg hN1 hirr
  obtain ⟨h_arg_3784, -, h_arg_4862, -⟩ := D.field_linear_independence a N (𝓞 F) rational_matrix_algebra_extension_condition F (algebraMap (𝓞 F) F) hN1 (bivariate_bounds_of_weighted_bounds h_loc_23403)
  have submodule_dimension := h_arg_3784 fun u w hu _ hR => h_arg_5475 u w hu.1 hR
  have h_loc_7950 := h_arg_4862 fun x y _ hy hxy => h_arg_9501 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_arg_1867 * MultivariatePolynomialRelations, mul_ne_zero h_le_6110 h_arg_5231, ?_, ?_⟩
  · calc derivation_finset_prod (h_arg_1867 * MultivariatePolynomialRelations) ≤ derivation_finset_prod h_arg_1867 + derivation_finset_prod MultivariatePolynomialRelations := translated_modular_norm.integer_height_mul_le _ _
      _ ≤ _ := add_le_add (h_arg_7948.trans (D.weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ hC))
          (h_arg_7690.trans (D.weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ hC))
      _ = (D.logarithmic_degree_bound_parameter a N d : ℝ) * (1 + Λ) := by unfold D.logarithmic_degree_bound_parameter; push_cast; ring
      _ ≤ exists_valuation_adapted_coordinates a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold exists_valuation_adapted_coordinates
          exact_mod_cast polynomial_degree_bound_le_pow ha hN
  · intro p _ φ h_loc_19534 h_lt_359
    have h_loc_3842 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : padic_matrix_set_transform p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p E).mp h)
    have rR := h_arg_9307 (padic_matrix_set_transform p) φ (h_loc_3842 h_arg_1867 fun h => h_loc_19534 (dvd_mul_of_dvd_left h MultivariatePolynomialRelations))
    have coordinate_relation_splitting := h_arg_12604 (padic_matrix_set_transform p) φ (h_loc_3842 MultivariatePolynomialRelations fun h => h_loc_19534 (dvd_mul_of_dvd_right h h_arg_1867))
    have hlo_121 := h_ne_zero_631.map φ
    obtain ⟨-, h_arg_5604, -, h_arg_4244⟩ := D.field_linear_independence a N (𝓞 F) rational_matrix_algebra_extension_condition (padic_matrix_set_transform p) φ hN1 (bivariate_bounds_of_weighted_bounds hlo_121)
    by_contra hni
    rw [hlo_121.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, eq_zero_of_rat_mul_integral, hg0⟩ := hni fun h1 => by
      have := hlo_121.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨h_ne_zero_260, h_mem_2233⟩ := hp D.curve_field_criterion_holds (padic_matrix_set_transform p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      hlo_121.deg h_lt_359 (differential_height_of_rank_one_bounds hlo_121)
    rcases h_mem_2233 with ⟨u, w, hu, hw', hR, eva_108⟩ | ⟨x, y, hx, hy, hxy, eva_108⟩
    · have := h_arg_5604 h_ne_zero_260 u w hu hw' hR eva_108; omega
    · have := h_arg_4244 x y hx hy hxy eva_108; omega

end w_arith.IntegralPoints_1
