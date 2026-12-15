import P.DerivedDegreeBound_M63155
import P.UniformIntegralityConditionHolds_M68459
import P.WeightedMonicCoefficientEstimate_M82513
import P.HouseZero_M17239
import P.MultivariatePolynomialCriterionHolds_M46060

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem homogeneous_of_map_1 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem witt_polynomial_map_eq_map_1 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    witt_polynomial_map σ G = G.map (MvPolynomial.map (witt_constant_coeff_1.comp σ)) := by
  rw [witt_polynomial_map, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem derivative_coeff_total_degree_le {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.factor_coeff_total_degree_le (i + 1)

private theorem weighted_degree_height_estimate {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (h_arg_12153 : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (h_arg_10870 : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (iteration_bound a N : ℝ) * (1 + Λ) := by
  have h_lt_325 : 0 ≤ L := by rw [hL]; positivity
  have hlo_200 : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have polynomial_condition_6 : 1 ≤ W := by linarith
  have h_le_5311 : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have h_le_6454 : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have h_le_1874 : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have h_subset_83 : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have h_le_3369 : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have h_loc_23769 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast h_le_1874
  have h_loc_9699 : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have h_le_7130 : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast h_subset_83
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast h_le_3369
    linarith
  have h_le_5584 : 1 ≤ Y ^ 3 := one_le_pow₀ h_le_6454
  have h_le_4769 : 1 ≤ Y ^ 6 := one_le_pow₀ h_le_6454
  have h_le_4216 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ h_le_6454 (by norm_num)
  have h_loc_9766 : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_5311 5)
  have h_le_1736 : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right h_loc_9766 (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have h_le_2429 : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) polynomial_condition_6
  have h_ne_zero_368 : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have h_loc_22505 := mul_le_mul_of_nonneg_right h_le_4769 hΛ
    have h_loc_23428 : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul h_loc_9699 h_loc_23428 (add_nonneg h_ne_zero_368 h_lt_325) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_12726 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_le_7178 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_loc_5194 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have h_lt_780 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    h_arg_12153.trans (mul_le_mul hsY (by linarith) (add_nonneg hlo_200 h_le_7178) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    h_arg_10870.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg hlo_200 h_lt_780) (by norm_num))
  have h_loc_24118 : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_5311 13)
  have h_le_648 : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right h_loc_24118 (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (iteration_bound a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold iteration_bound
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right h_le_648 hu0
    _ = (iteration_bound a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem integral_estimate_iteration_bound : uniform_local_bound_1 iteration_bound := by
  intro a N F _ _ rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have hne_107 : WeightedMonicPolynomial a N rational_matrix_algebra_extension_condition := hI.form
  have combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have hei_103 := hI.lead
  have h_mem_428 := hI.data
  have h_loc_20484 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have h_loc_17461 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have nonvanishing_on_closed_ball_of_frequently : ∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have h_inj_60 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have h_loc_21149 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (derivative (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [multivariate_polynomial_criterion_holds (𝓞 F) K f rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) hne_107.monic, Polynomial.derivative_map]
    rfl
  have h_loc_18251 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)) =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (specialize_bivariate_coeffs_2 (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_arg_5326)) := by
    intro K _ f
    rw [multivariate_polynomial_criterion_holds (𝓞 F) K f rational_matrix_algebra_extension_condition _ hne_107.monic, map_polynomial_substitution_2]
    rfl
  have h_loc_1869 := h_loc_21149 F (algebraMap (𝓞 F) F)
  have h_loc_21889 := h_loc_18251 F (algebraMap (𝓞 F) F)
  have h_loc_24721 := resultant_derivative_homogeneous h_mem_428.form
  have h_loc_20106 := specialized_resultant_homogeneous h_mem_428.form h_mem_428.a1 h_mem_428.homogeneous_pred (α₁ : F) (β₁ : F)
  rw [hD] at h_loc_24721
  rw [he] at h_loc_20106
  have h_loc_10769 : (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).IsHomogeneous D :=
    homogeneous_of_map_1 h_inj_60 (by rw [h_loc_1869]; exact h_loc_24721)
  have h_loc_21768 : (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)).IsHomogeneous e :=
    homogeneous_of_map_1 h_inj_60 (by rw [h_loc_21889]; exact h_loc_20106)
  have h_loc_317 : h_arg_5326.IsHomogeneous (a - 1) := homogeneous_of_map_1 h_inj_60 h_mem_428.homogeneous_pred
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_lt_325 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_loc_11858 : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := combine_polynomial_atlases i m
    linarith
  have h_loc_15832 := weighted_monic_coefficient_estimate_1 (H := derivative rational_matrix_algebra_extension_condition) h_lt_325 hne_107
    ((Polynomial.natDegree_derivative_le rational_matrix_algebra_extension_condition).trans (by rw [hne_107.deg]; omega))
    (derivative_coeff_total_degree_le hne_107) h_loc_11858
    (fun i m => by have := transformed_coeff_log_bound hne_107 hΛ combine_polynomial_atlases i m; linarith)
  have h_loc_15388 := weighted_monic_coefficient_estimate_1 (H := binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326) h_lt_325 hne_107
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => directional_coeff_eq_zero hne_107 hi.le)
    (fun i => (transformed_coeff_homogeneous hne_107 h_mem_428.a1 h_loc_317 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_loc_11858 (fun i m => by have := homogeneous_coefficient_height_bound hne_107 h_mem_428.a1 h_loc_317 hΛ combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have hlo_200 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((atlas_endomorphism P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_of_homogeneous hP k
    rw [hm]
    exact hb m
  set A := ternary_coefficient_matrix_1 e D (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)))
    with hA
  have h_loc_23078 : ∀ i j, lie_hom_of_commutator (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_10769 h_loc_15832 _
      · exact (log_max_one_house_zero (F := F)).trans_le hlo_200
    | right j =>
      simp only [hA, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_21768 h_loc_15388 _
      · exact (log_max_one_house_zero (F := F)).trans_le hlo_200
  obtain ⟨E₁, h_loc_9427, h_arg_12153, h_arg_13301⟩ := uniform_integrality_condition_holds F (e + D) (e + D) A l hlo_200 h_loc_23078
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))).coeff D
    with hA₀
  obtain ⟨E₂, h_loc_11752, h_arg_10870, h_arg_3016⟩ := uniform_integrality_condition_holds F 1 1 A₀ l hlo_200 (fun _ _ => hentry _ _ h_loc_10769 h_loc_15832 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_loc_9427 h_loc_11752, ?_, ?_⟩
  · exact (log_house_mul_le_add E₁ E₂).trans (weighted_degree_height_estimate he hD hΛ rfl rfl rfl h_arg_12153 h_arg_10870)
  ·
    intro p _ σ h_loc_19534 _ h h_le_3732 h_loc_110
    set φp : 𝓞 F →+* padic_matrix_set_transform p := witt_constant_coeff_1.comp σ with h_loc_3449
    have hu : IsUnit (φp (E₁ * E₂)) := h_loc_19534.map witt_constant_coeff_1
    rw [map_mul, IsUnit.mul_iff] at hu
    have h_loc_5437 : φp E₁ ≠ 0 := hu.1.ne_zero
    have h_loc_13730 : φp E₂ ≠ 0 := hu.2.ne_zero
    have h_loc_10644 := witt_polynomial_map_eq_map_1 σ rational_matrix_algebra_extension_condition
    have h_loc_22085 : MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
        exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) := by
      rw [h_loc_10644]
      exact h_loc_21149 (padic_matrix_set_transform p) φp
    have h_loc_22151 : MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)) = exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition)
        (specialize_bivariate_coeffs_2 (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff_1 (σ α₁)) (witt_constant_coeff_1 (σ β₁)) (h_arg_5326.map (witt_constant_coeff_1.comp σ))) := by
      rw [h_loc_10644]
      exact h_loc_18251 (padic_matrix_set_transform p) φp
    rw [← h_loc_22085] at h_le_3732
    rw [← h_loc_22151] at h_loc_110
    have h_loc_7962 := h_loc_10769.map φp
    have h_loc_15294 := h_loc_21768.map φp
    have h_ne_zero_190 : algebraMap (𝓞 F) F ((atlas_endomorphism (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_atlas_endomorphism, h_loc_1869, ← eval_zero_one_eq_top_coeff h_loc_24721]
      exact hei_103
    have h_ne_zero_990 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) ≠ 0 := by
      rw [eval_zero_one_eq_top_coeff h_loc_7962, ← map_atlas_endomorphism, Polynomial.coeff_map]
      intro h0
      have hr := h_arg_3016 (padic_matrix_set_transform p) φp h_loc_13730
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_ne_zero_190)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have val_151 := total_degree_le_specialized_degree h_loc_7962 h_ne_zero_990 h_le_3732
    have h_ne_zero_960 : atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))) ≠ 0 := by
      intro h0
      apply h_ne_zero_990
      rw [eval_zero_one_eq_top_coeff h_loc_7962, h0, Polynomial.coeff_zero]
    have hD1 := degree_add_rank_le_of_dvd (e := e) ((nat_degree_atlas_endomorphism_le _).trans h_loc_7962.totalDegree_le) h_ne_zero_960
      ((nat_degree_atlas_endomorphism_le _).trans h_loc_15294.totalDegree_le) (map_dvd atlas_endomorphism h_le_3732) (map_dvd atlas_endomorphism h_loc_110)
    have h_loc_15843 : A.map φp = ternary_coefficient_matrix_1 e D (atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))))
        (atlas_endomorphism (MvPolynomial.map φp (bivariate_resultant_1 rational_matrix_algebra_extension_condition (binary_polynomial_transform_1 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)))) := by
      rw [hA, ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism]
    have hAF : A.map (algebraMap (𝓞 F) F) = ternary_coefficient_matrix_1 e D
        (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))))
        (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (specialize_bivariate_coeffs_2 (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism, h_loc_1869, h_loc_21889]
    have hcF : (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)))).coeff D ≠ 0 := by
      rw [← eval_zero_one_eq_top_coeff h_loc_24721]
      exact hei_103
    have h_loc_19958 : (atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_atlas_endomorphism_le _).trans h_loc_24721.totalDegree_le) hcF
    have h_ne_zero_188 : atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have analytic_norm_bound_eq := le_gcd_degree_add_rank (e := e) h_loc_19958 h_ne_zero_188 ((nat_degree_atlas_endomorphism_le _).trans h_loc_20106.totalDegree_le)
    have hC := gcd_endomorphism_degree_bound h_loc_24721 h_loc_20106 h_mem_428.R h_ne_zero_188
    have hrank := h_arg_13301 (padic_matrix_set_transform p) φp h_loc_5437
    rw [h_loc_15843, hAF] at hrank
    omega

end w_arith.AllDegreesForm_1
