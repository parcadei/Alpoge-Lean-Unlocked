import P.FgAdjoinAndIsTranscendenceBasis_M25665
import P.NestedCoeffEq_M83573
import P.BaseChangeOfCompatibleMaps_M10989

noncomputable section
namespace w_arith.D
open NumberField Polynomial Ari_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def logarithmic_degree_bound_parameter (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N) *
      (degree_cutoff_2 a N + (3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N) *
      (degree_cutoff_2 a N + (2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N + 3)

theorem iterated_polynomial_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    to_iterated_polynomial (G.map (MvPolynomial.map φ)) = (to_iterated_polynomial G).map (mapRingHom φ) := by
  unfold to_iterated_polynomial
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem exists_polynomial_ideal_witness {K : Type} [Field K] {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    (dehomogenize_ne_zero_of_is_homogeneous G).Monic ∧ (dehomogenize_ne_zero_of_is_homogeneous G).natDegree = N ∧ bivariate_polynomial_bounds N (a * N) (dehomogenize_ne_zero_of_is_homogeneous G) ∧ DifferentialHeightData a (a * N : ℕ) (dehomogenize_ne_zero_of_is_homogeneous G) := by
  have hc : ∀ i, (dehomogenize_ne_zero_of_is_homogeneous G).coeff i ≠ 0 → i ≤ N ∧ ((dehomogenize_ne_zero_of_is_homogeneous G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have nonnegative_scale_3 : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [degree_dehomogenize hG]; omega))
    exact ⟨nonnegative_scale_3, by rw [nested_coeff_eq]; exact nat_degree_tripotent_polynomial_le (hG.hom i nonnegative_scale_3)⟩
  refine ⟨dehomogenize_monic hG, degree_dehomogenize hG, ⟨(degree_dehomogenize hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (dehomogenize_ne_zero_of_is_homogeneous G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((dehomogenize_ne_zero_of_is_homogeneous G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem le_self_pairing_bound {a N d : ℕ} (ha : 1 ≤ a) : N ≤ self_pairing_eq_one_of_not_isomorphic a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold self_pairing_eq_one_of_not_isomorphic polynomial_degree_bound_1
  nlinarith

theorem weighted_logarithmic_degree_bound (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem singular_etale_chart_map {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    CommonFormallyEtaleHypersurfaceChart a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem polynomial_degree_bound_valid (hb : bivariate_matrix_rank_drop_of_common_zero) (hs : bivariate_matrix_entry_log_bound) (hr : rank_le_specialized_rank_away_from_exception) (hk : number_field_polynomial_condition_32) (hw : prime_polynomial_condition_43) :
    interpolation_bound_condition logarithmic_degree_bound_parameter := by
  have h0 := polynomial_field_ring_result
  have hp := polynomial_field_result
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases
  have hN1 : 1 ≤ N := by have := h_mem_428.N2; omega
  have hC : 1 ≤ degree_cutoff_2 a N := Nat.succ_le_of_lt (by unfold degree_cutoff_2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (degree_cutoff_2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ degree_cutoff_2 a N); linarith
  obtain ⟨h_arg_9349, h_arg_2953⟩ := hs a N F rational_matrix_algebra_extension_condition Λ hΛ hne_107 combine_polynomial_atlases
  obtain ⟨h_arg_1867, h_le_6110, h_arg_7948, h_arg_9307⟩ := hr d F hd _ _ (bivariate_coefficient_matrix a N (to_iterated_polynomial rational_matrix_algebra_extension_condition)) _ hl h_arg_9349
  obtain ⟨MultivariatePolynomialRelations, h_arg_5231, h_arg_7690, h_arg_12604⟩ := hr d F hd _ _ (bivariate_coefficient_matrix_1 a N (to_iterated_polynomial rational_matrix_algebra_extension_condition)) _ hl h_arg_2953
  have h_loc_13739 : CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial rational_matrix_algebra_extension_condition) := hne_107.base_change_of_compatible_maps (algebraMap (𝓞 F) F)
  have h_loc_23403 : (to_iterated_polynomial rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap (𝓞 F) F)) = dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition) := (iterated_polynomial_map _ rational_matrix_algebra_extension_condition).symm
  obtain ⟨definable_is_homogeneous, h_loc_12245, hbF, -⟩ := exists_polynomial_ideal_witness h_loc_13739
  have h_loc_16530 := singular_etale_chart_map (algebraMap F (AlgebraicClosure F)) h_loc_13739
  have h_loc_5515 := irreducible_dehomogenization h_loc_16530 h_mem_428.minimal_relation_of_independent_eval
  have h_loc_18482 : dehomogenize_ne_zero_of_is_homogeneous ((map_integral_polynomial rational_matrix_algebra_extension_condition).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := iterated_polynomial_map _ _
  rw [h_loc_18482] at h_loc_5515
  obtain ⟨h_arg_5475, h_arg_9501⟩ := h0 hk F N (dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition)) definable_is_homogeneous h_loc_12245 hN1 h_loc_5515
  obtain ⟨h_arg_3784, -, h_arg_4862, -⟩ := hb a N (𝓞 F) (to_iterated_polynomial rational_matrix_algebra_extension_condition) F (algebraMap (𝓞 F) F) hN1 (by rw [h_loc_23403]; exact hbF)
  rw [h_loc_23403] at h_arg_3784 h_arg_4862
  have submodule_dimension := h_arg_3784 fun u w hu _ hR => h_arg_5475 u w hu.1 hR
  have h_loc_7950 := h_arg_4862 fun x y _ hy hxy => h_arg_9501 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_arg_1867 * MultivariatePolynomialRelations, mul_ne_zero h_le_6110 h_arg_5231, ?_, ?_⟩
  · calc derivation_finset_prod (h_arg_1867 * MultivariatePolynomialRelations) ≤ derivation_finset_prod h_arg_1867 + derivation_finset_prod MultivariatePolynomialRelations := translated_modular_norm.integer_height_mul_le _ _
      _ ≤ _ := add_le_add (h_arg_7948.trans (weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ hC)) (h_arg_7690.trans (weighted_logarithmic_degree_bound _ _ _ _ Λ hΛ hC))
      _ = (logarithmic_degree_bound_parameter a N d : ℝ) * (1 + Λ) := by unfold logarithmic_degree_bound_parameter; push_cast; ring
  · intro p _ σ h_loc_19534 hkp
    have h_loc_3842 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : padic_matrix_set_transform p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p E).mp h)
    have rR := h_arg_9307 (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) (h_loc_3842 h_arg_1867 fun h => h_loc_19534 (dvd_mul_of_dvd_left h MultivariatePolynomialRelations))
    have coordinate_relation_splitting := h_arg_12604 (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) (h_loc_3842 MultivariatePolynomialRelations fun h => h_loc_19534 (dvd_mul_of_dvd_right h h_arg_1867))
    have h_loc_1442 : CommonFormallyEtaleHypersurfaceChart a N (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by rw [witt_polynomial_map_eq_map]; exact hne_107.base_change_of_compatible_maps _
    have hlo_121 : (to_iterated_polynomial rational_matrix_algebra_extension_condition).map (mapRingHom (witt_constant_coeff_1.comp σ)) = dehomogenize_ne_zero_of_is_homogeneous (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by
      rw [witt_polynomial_map_eq_map]; exact (iterated_polynomial_map _ rational_matrix_algebra_extension_condition).symm
    obtain ⟨-, hnp, polynomial_estimate_of_embedding_weights, hwp⟩ := exists_polynomial_ideal_witness h_loc_1442
    obtain ⟨-, h_arg_5604, -, h_arg_4244⟩ := hb a N (𝓞 F) (to_iterated_polynomial rational_matrix_algebra_extension_condition) (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) hN1 (by rw [hlo_121]; exact polynomial_estimate_of_embedding_weights)
    rw [hlo_121] at h_arg_5604 h_arg_4244
    have h_lt_359 : N < p := lt_of_le_of_lt (le_self_pairing_bound h_mem_428.a1) hkp
    by_contra hni
    rw [h_loc_1442.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, eq_zero_of_rat_mul_integral, hg0⟩ := hni fun h1 => by
      have := h_loc_1442.deg; rw [h1, natDegree_one] at this; omega
    have hfac : dehomogenize_ne_zero_of_is_homogeneous (witt_polynomial_map σ rational_matrix_algebra_extension_condition) = dehomogenize_ne_zero_of_is_homogeneous f * dehomogenize_ne_zero_of_is_homogeneous g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_ne_zero_260, h_mem_2233⟩ := hp hw (padic_matrix_set_transform p) p a N _ (dehomogenize_ne_zero_of_is_homogeneous f) (dehomogenize_ne_zero_of_is_homogeneous g) hfac (hf.map _) (hg.map _)
      (by unfold dehomogenize_ne_zero_of_is_homogeneous; rw [hf.natDegree_map]; omega) (by unfold dehomogenize_ne_zero_of_is_homogeneous; rw [hg.natDegree_map]; omega) hnp h_lt_359 hwp
    rcases h_mem_2233 with ⟨u, w, hu, hw', hR, eva_108⟩ | ⟨x, y, hx, hy, hxy, eva_108⟩
    · have := h_arg_5604 h_ne_zero_260 u w hu hw' hR eva_108; omega
    · have := h_arg_4244 x y hx hy hxy eva_108; omega

end w_arith.D
