import P.TransformedCoeffLogBound_M42691
import P.FgAdjoinAndIsTranscendenceBasis_M21476
import P.BivariateDegreeOfIdealCondition_M16247
import P.OptionalVariableCoefficientFormula_M27491

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Ari_102 w_arith w_arith.D
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def logarithmic_degree_bound_parameter (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + independence_bound a N) *
      (degree_cutoff_2 a N + (3 * N + 1) * (3 * a * N + 1) + independence_bound a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + paired_difference_degree_cutoff a N) *
      (degree_cutoff_2 a N + (2 * N + 1) * (2 * a * N + 1) + paired_difference_degree_cutoff a N + 3)

private theorem le_self_pairing_bound {a N d : ℕ} (ha : 1 ≤ a) : N ≤ polynomial_size_bound_by_degree a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold polynomial_size_bound_by_degree augmented_bidegree_bound
  nlinarith

private theorem weighted_logarithmic_degree_bound (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem weighted_monic_specialization_estimate :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w_arith.derivation_finset_prod E ≤ logarithmic_degree_bound_parameter a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E →
            polynomial_size_bound_by_degree a N d < p →
          Irreducible (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 _ combine_polynomial_atlases
  have hN1 : 1 ≤ N := by have := h_mem_428.N2; omega
  have hC : 1 ≤ degree_cutoff_2 a N := Nat.succ_le_of_lt (by unfold degree_cutoff_2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (degree_cutoff_2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ degree_cutoff_2 a N); linarith
  obtain ⟨h_arg_9349, h_arg_2953⟩ := weighted_monic_height_estimate a N F rational_matrix_algebra_extension_condition Λ hΛ hne_107 combine_polynomial_atlases
  obtain ⟨h_arg_1867, h_le_6110, h_arg_7948, h_arg_9307⟩ := exists_integer_of_matrix_height_bound d F hd _ _
    (bivariate_transform_coeff_matrix a N (specialize_coefficients_2 rational_matrix_algebra_extension_condition)) _ hl h_arg_9349
  obtain ⟨MultivariatePolynomialRelations, h_arg_5231, h_arg_7690, h_arg_12604⟩ := exists_integer_of_matrix_height_bound d F hd _ _
    (polynomial_coefficient_matrix a N (specialize_coefficients_2 rational_matrix_algebra_extension_condition)) _ hl h_arg_2953
  have h_loc_13739 : CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial rational_matrix_algebra_extension_condition) := singular_etale_chart_of_map hne_107 (algebraMap (𝓞 F) F)
  have h_loc_23403 : (specialize_coefficients_2 rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap (𝓞 F) F)) =
      Curves_1.atlas_endomorphism (map_integral_polynomial rational_matrix_algebra_extension_condition) := (polynomial_transform_map _ rational_matrix_algebra_extension_condition).symm
  obtain ⟨definable_is_homogeneous, h_loc_12245, hbF, -⟩ := exists_polynomial_ideal_witness h_loc_13739
  have hirr := irreducible_atlas_endomorphism (singular_etale_chart_map (algebraMap F (AlgebraicClosure F)) h_loc_13739)
      h_mem_428.minimal_relation_of_independent_eval
  rw [show Curves_1.atlas_endomorphism _ = _ from polynomial_transform_map _ _] at hirr
  obtain ⟨h_arg_5475, h_arg_9501⟩ := irreducible_derivation_criterion F N _ definable_is_homogeneous h_loc_12245 hN1 hirr
  obtain ⟨h_arg_3784, -, h_arg_4862, -⟩ := bivariate_degree_product_estimate a N (𝓞 F) (specialize_coefficients_2 rational_matrix_algebra_extension_condition) F
    (algebraMap (𝓞 F) F) hN1 (by rw [h_loc_23403]; exact hbF)
  rw [h_loc_23403] at h_arg_3784 h_arg_4862
  have submodule_dimension := h_arg_3784 fun u w hu _ hR => h_arg_5475 u w hu.1 hR
  have h_loc_7950 := h_arg_4862 fun x y _ hy hxy => h_arg_9501 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_arg_1867 * MultivariatePolynomialRelations, mul_ne_zero h_le_6110 h_arg_5231, ?_, fun p _ σ h_loc_19534 hkp => ?_⟩
  · calc w_arith.derivation_finset_prod (h_arg_1867 * MultivariatePolynomialRelations) ≤ w_arith.derivation_finset_prod h_arg_1867 + w_arith.derivation_finset_prod MultivariatePolynomialRelations := integer_weight_mul_le_2 _ _
      _ ≤ _ := add_le_add (h_arg_7948.trans (weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ))
          (h_arg_7690.trans (weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ))
      _ = (logarithmic_degree_bound_parameter a N d : ℝ) * (1 + Λ) := by unfold logarithmic_degree_bound_parameter; push_cast; ring
  have h_loc_3842 (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : padic_matrix_set_transform p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p E).mp h)
  have rR := h_arg_9307 (padic_matrix_set_transform p) (witt_constant_coeff.comp σ) (h_loc_3842 h_arg_1867 fun h => h_loc_19534 (dvd_mul_of_dvd_left h MultivariatePolynomialRelations))
  have coordinate_relation_splitting := h_arg_12604 (padic_matrix_set_transform p) (witt_constant_coeff.comp σ) (h_loc_3842 MultivariatePolynomialRelations fun h => h_loc_19534 (dvd_mul_of_dvd_right h h_arg_1867))
  have complex_function_pairing : CommonFormallyEtaleHypersurfaceChart a N (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by rw [witt_polynomial_map_eq_map]; exact singular_etale_chart_of_map hne_107 _
  have hlo_121 : (specialize_coefficients_2 rational_matrix_algebra_extension_condition).map (mapRingHom (witt_constant_coeff.comp σ)) = Curves_1.atlas_endomorphism
      (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by
    rw [witt_polynomial_map_eq_map]; exact (polynomial_transform_map _ rational_matrix_algebra_extension_condition).symm
  obtain ⟨-, hnp, polynomial_estimate_of_embedding_weights, hwp⟩ := exists_polynomial_ideal_witness complex_function_pairing
  obtain ⟨-, h_arg_5604, -, h_arg_4244⟩ := bivariate_degree_product_estimate a N (𝓞 F) (specialize_coefficients_2 rational_matrix_algebra_extension_condition) (padic_matrix_set_transform p)
    (witt_constant_coeff.comp σ) hN1 (by rw [hlo_121]; exact polynomial_estimate_of_embedding_weights)
  rw [hlo_121] at h_arg_5604 h_arg_4244
  have h_lt_359 : N < p := (le_self_pairing_bound h_mem_428.a1).trans_lt hkp
  by_contra hni
  rw [complex_function_pairing.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, eq_zero_of_rat_mul_integral, hg0⟩ := hni fun h1 => by
    have := complex_function_pairing.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨has_matrix_derivative_at_ratio, h_mem_2233⟩ := derivative_ne_zero_of_factorization (padic_matrix_set_transform p) p a N _ (Curves_1.atlas_endomorphism f)
      (Curves_1.atlas_endomorphism g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold Curves_1.atlas_endomorphism; rw [hf.natDegree_map]; omega)
    (by unfold Curves_1.atlas_endomorphism; rw [hg.natDegree_map]; omega)
    hnp h_lt_359 hwp
  rcases h_mem_2233 with ⟨u, w, hu, hw, hR, eva_108⟩ | ⟨x, y, hx, hy, hxy, eva_108⟩
  · have := h_arg_5604 has_matrix_derivative_at_ratio u w hu hw hR eva_108; omega
  · have := h_arg_4244 x y hx hy hxy eva_108; omega

def combined_degree_bound_3 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem weighted_monic_integral_estimate :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w_arith.derivation_finset_prod E ≤ (combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E →
            polynomial_size_bound_by_degree a N d < p →
          PointedSingularEtaleChart a N (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff (σ α₁)) (witt_constant_coeff (σ β₁)) (h_arg_5326.map
              (witt_constant_coeff.comp σ)) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  obtain ⟨period_growth_condition_1, h_le_943, h_arg_869, h_arg_9016⟩ :=
    weighted_monic_integral_estimate_1 a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  obtain ⟨Ei, h_loc_24041, h_arg_1640, h_arg_14104⟩ :=
    weighted_monic_specialization_estimate a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases
  refine ⟨period_growth_condition_1 * Ei, mul_ne_zero h_le_943 h_loc_24041, ?_, fun p _ σ h_loc_19534 hkp => ?_⟩
  · calc w_arith.derivation_finset_prod (period_growth_condition_1 * Ei) ≤ w_arith.derivation_finset_prod period_growth_condition_1 + w_arith.derivation_finset_prod Ei := integer_weight_mul_le_2 _ _
      _ ≤ _ := add_le_add h_arg_869 h_arg_1640
      _ = _ := by simp only [combined_degree_bound_3, Nat.cast_add]; ring
  have homogeneous_pred : h_arg_5326.IsHomogeneous (a - 1) :=
    homogeneous_of_map_homogeneous (IsFractionRing.injective (𝓞 F) F) h_mem_428.homogeneous_pred
  refine ⟨h_mem_428.a1, h_mem_428.N2, ?_, homogeneous_pred.map _, h_arg_14104 p σ (fun h => h_loc_19534 (dvd_mul_of_dvd_right h period_growth_condition_1)) hkp,
    h_arg_9016 p σ (fun h => h_loc_19534 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [witt_polynomial_map_eq_map]
  exact singular_etale_chart_of_map hne_107 _

end ExplicitBounds_1.Curves_1
