import P.GeometricSumBound_M27105
import P.ExistsInjectiveMinorOfRank_M41066
import P.TernaryCoefficientMatrixMap_M51868
import P.IntegerWeightMulLe_M93981

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section

def scaled_pred_sum (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def recursive_degree_estimate_1 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * scaled_pred_sum a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * scaled_pred_sum a N + 3)

end

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F]

private theorem transformed_coeff_log_bound {a N : ℕ} {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := log_house_nat_cast_le (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [log_house_mul_le ((i : F)       + 1) (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff m : 𝓞 F) : F),
      combine_polynomial_atlases (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show rational_matrix_algebra_extension_condition.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem homogeneous_polynomial_height_estimate {a N : ℕ}
    {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (homogeneous_pred : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((bivariate_polynomial_transform_3 rational_matrix_algebra_extension_condition α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have analytic_polynomial_condition_of_special_linear : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (rational_matrix_algebra_extension_condition.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_max_one_house_zero]
      exact analytic_polynomial_condition_of_special_linear
    have exists_weighted_homogeneous_monic_relation := support_degree_le_product hG i (MvPolynomial.mem_support_iff.2 hc)
    have uniform_intermediate_valuation_condition_1 : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at exists_weighted_homogeneous_monic_relation ⊢ <;> omega
    have val_151 := log_house_nat_cast_le (F := F) (m k + 1)
    push_cast at val_151 ⊢
    linarith [log_house_mul_le (γ : F)
        ((((rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      log_house_mul_le (((rational_matrix_algebra_extension_condition.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      combine_polynomial_atlases i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (rational_matrix_algebra_extension_condition.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := binary_support_card_bound (homogeneous_pred.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := log_house_sum_le lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (rational_matrix_algebra_extension_condition.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with wed_100
    · rw [mul_comm (rational_matrix_algebra_extension_condition.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := log_house_nat_cast_le (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [log_house_mul_le ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          log_house_mul_le ((i : F) + 1) (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, combine_polynomial_atlases (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show rational_matrix_algebra_extension_condition.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [log_max_one_house_zero]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [coeff_directional_derivative_1]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := log_house_add_le (by positivity) (log_house_add_le analytic_polynomial_condition_of_special_linear h0 h1) hL
  linarith

end CommonModulusApproximation_1

private theorem map_residue_specialization {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (bivariate_eliminant G H) =
      exists_residue_specialization (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  map_binary_transform _ _ f G H hG

theorem weighted_monic_integral_estimate_1 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition → Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ w_arith.derivation_finset_prod E ≤ (recursive_degree_estimate_1 auxiliary_degree_bound_2) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ E →
            polynomial_size_bound_by_degree a N d < p →
          ∀ h : OrthogonalTripotentDecomposition (padic_matrix_set_transform p), h ∣ exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) →
            h ∣ exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (specialize_bivariate_coeffs_2 (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff (σ α₁)) (witt_constant_coeff (σ
                β₁)) (h_arg_5326.map
              (witt_constant_coeff.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hΛ hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  classical
  set cr := auxiliary_degree_bound_2 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := bivariate_eliminant rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)
  set Φ := bivariate_eliminant rational_matrix_algebra_extension_condition (bivariate_polynomial_transform_3 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326)
  have h_loc_21149 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (derivative (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [map_residue_specialization f hne_107.monic, Polynomial.derivative_map]
  have h_loc_18251 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      exists_residue_specialization (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f))
        (specialize_bivariate_coeffs_2 (rational_matrix_algebra_extension_condition.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_arg_5326)) := by
    intro K _ f
    rw [map_residue_specialization f hne_107.monic, map_specialized_polynomial]
    rfl
  have h_loc_1869 := h_loc_21149 F (algebraMap (𝓞 F) F)
  have h_loc_21889 := h_loc_18251 F (algebraMap (𝓞 F) F)
  have h_loc_24721 := hD ▸ resultant_derivative_homogeneous h_mem_428.form
  have h_loc_20106 := he ▸ specialized_resultant_homogeneous h_mem_428.form h_mem_428.a1 h_mem_428.homogeneous_pred (α₁ : F) (β₁ : F)
  have h_loc_15054 : Δ.IsHomogeneous D := homogeneous_of_map_homogeneous hinj (h_loc_1869 ▸ h_loc_24721)
  have h_loc_8411 : Φ.IsHomogeneous e := homogeneous_of_map_homogeneous hinj (h_loc_21889 ▸ h_loc_20106)
  have homogeneous_pred : h_arg_5326.IsHomogeneous (a - 1) := homogeneous_of_map_homogeneous hinj h_mem_428.homogeneous_pred
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have h_lt_325 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_loc_11858 : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [combine_polynomial_atlases i m]
  have h_loc_15832 := number_field_monic_polynomial_bound a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) L h_lt_325 hne_107
    ((Polynomial.natDegree_derivative_le rational_matrix_algebra_extension_condition).trans (by rw [hne_107.natDegree_eq]; omega))
    (fun i => (derivative_coeff_homogeneous hne_107 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_loc_11858 (fun i m => by linarith [transformed_coeff_log_bound hne_107 hΛ combine_polynomial_atlases i m])
  have h_loc_15388 := number_field_monic_polynomial_bound a N d F hd rational_matrix_algebra_extension_condition (bivariate_polynomial_transform_3 rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326) L
    h_lt_325 hne_107
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_transform_eq_zero_of_le hne_107 hi.le)
    (fun i => (coeff_is_homogeneous_1 hne_107 h_mem_428.a1 homogeneous_pred α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_loc_11858 (fun i m => homogeneous_polynomial_height_estimate hne_107 h_mem_428.a1 homogeneous_pred hΛ combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have hlo_200 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((ExplicitBounds_1.atlas_endomorphism P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_of_homogeneous hP k
    exact hm ▸ hb m
  set A := ternary_coefficient_matrix_1 e D (ExplicitBounds_1.atlas_endomorphism Δ) (ExplicitBounds_1.atlas_endomorphism Φ)
  have h_loc_23078 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_15054 h_loc_15832 _
      · rw [log_max_one_house_zero]
        exact hlo_200
    | right j =>
      simp only [A, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_loc_8411 h_loc_15388 _
      · rw [log_max_one_house_zero]
        exact hlo_200
  obtain ⟨E₁, h_loc_9427, h_arg_12153, h_arg_13301⟩ := exists_integer_of_matrix_height_bound d F hd (e + D) (e + D) A l hlo_200 h_loc_23078
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (ExplicitBounds_1.atlas_endomorphism Δ).coeff D
  obtain ⟨E₂, h_loc_11752, h_arg_10870, h_arg_3016⟩ :=
    exists_integer_of_matrix_height_bound d F hd 1 1 A₀ l hlo_200 (fun _ _ => hentry _ _ h_loc_15054 h_loc_15832 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_loc_9427 h_loc_11752, ?_, ?_⟩
  ·
    have hS : scaled_pred_sum a N = e + D := by rw [scaled_pred_sum, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have h_loc_11375 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have first_period_eq : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_loc_12726 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_loc_5194 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : w_arith.derivation_finset_prod E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_arg_12153.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : w_arith.derivation_finset_prod E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_arg_10870.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((recursive_degree_estimate_1 auxiliary_degree_bound_2 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [recursive_degree_estimate_1, hS, C, cr]
      push_cast
      ring
    calc w_arith.derivation_finset_prod (E₁ * E₂) ≤ w_arith.derivation_finset_prod E₁ + w_arith.derivation_finset_prod E₂ := integer_weight_mul_le_2 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((recursive_degree_estimate_1 auxiliary_degree_bound_2 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ h_loc_19534 _ h h_le_3732 h_loc_110
    set φp : 𝓞 F →+* padic_matrix_set_transform p := witt_constant_coeff.comp σ
    have h_loc_16582 : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : padic_matrix_set_transform p) ≠ 0 := fun E hE h0 =>
      h_loc_19534 (((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p E).1 h0).trans hE)
    have h_loc_22085 : MvPolynomial.map φp Δ = exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (derivative (witt_polynomial_map σ rational_matrix_algebra_extension_condition)) := by
      rw [witt_polynomial_map_eq_map]
      exact h_loc_21149 (padic_matrix_set_transform p) φp
    have h_loc_22151 : MvPolynomial.map φp Φ = exists_residue_specialization (witt_polynomial_map σ rational_matrix_algebra_extension_condition)
        (specialize_bivariate_coeffs_2 (witt_polynomial_map σ rational_matrix_algebra_extension_condition) (witt_constant_coeff (σ α₁)) (witt_constant_coeff (σ β₁)) (h_arg_5326.map
                 (witt_constant_coeff.comp σ))) := by
      rw [witt_polynomial_map_eq_map]
      exact h_loc_18251 (padic_matrix_set_transform p) φp
    rw [← h_loc_22085] at h_le_3732
    rw [← h_loc_22151] at h_loc_110
    have h_loc_7962 := h_loc_15054.map φp
    have h_loc_15294 := h_loc_8411.map φp
    have hcF : (ExplicitBounds_1.atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)))).coeff D ≠
        0 := by
      rwa [← eval_zero_one_eq_top_coeff h_loc_24721]
    have h_ne_zero_990 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [eval_zero_one_eq_top_coeff h_loc_7962, ← map_atlas_endomorphism, Polynomial.coeff_map]
      intro h0
      have hr := h_arg_3016 (padic_matrix_set_transform p) φp (h_loc_16582 E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, map_atlas_endomorphism, h_loc_1869] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have h_ne_zero_960 : ExplicitBounds_1.atlas_endomorphism (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h_ne_zero_990
      rw [eval_zero_one_eq_top_coeff h_loc_7962, h0, Polynomial.coeff_zero]
    have val_151 := total_degree_le_specialized_degree h_loc_7962 h_ne_zero_990 h_le_3732
    have hD1 := degree_add_rank_le_of_dvd (e := e)
      ((nat_degree_atlas_endomorphism_le _).trans h_loc_7962.totalDegree_le) h_ne_zero_960
      ((nat_degree_atlas_endomorphism_le _).trans h_loc_15294.totalDegree_le) (map_dvd ExplicitBounds_1.atlas_endomorphism h_le_3732)
      (map_dvd ExplicitBounds_1.atlas_endomorphism h_loc_110)
    have h_loc_15843 : A.map φp = ternary_coefficient_matrix_1 e D (ExplicitBounds_1.atlas_endomorphism (MvPolynomial.map φp Δ))
        (ExplicitBounds_1.atlas_endomorphism (MvPolynomial.map φp Φ)) := by
      rw [ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism]
    have hAF : A.map (algebraMap (𝓞 F) F) = ternary_coefficient_matrix_1 e D
        (ExplicitBounds_1.atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))))
        (ExplicitBounds_1.atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (specialize_bivariate_coeffs_2 (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F)
          (h_arg_5326.map (algebraMap (𝓞 F) F))))) := by
      rw [ternary_coefficient_matrix_map, map_atlas_endomorphism, map_atlas_endomorphism, h_loc_1869, h_loc_21889]
    have h_ne_zero_188 : ExplicitBounds_1.atlas_endomorphism (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have analytic_norm_bound_eq := le_gcd_degree_add_rank (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((nat_degree_atlas_endomorphism_le _).trans h_loc_24721.totalDegree_le) hcF) h_ne_zero_188
      ((nat_degree_atlas_endomorphism_le _).trans h_loc_20106.totalDegree_le)
    have hC := gcd_endomorphism_degree_bound h_loc_24721 h_loc_20106 h_mem_428.R h_ne_zero_188
    have hrank := h_arg_13301 (padic_matrix_set_transform p) φp (h_loc_16582 E₁ (dvd_mul_right _ _))
    rw [h_loc_15843, hAF] at hrank
    omega

end ExplicitBounds_1.Curves_1
