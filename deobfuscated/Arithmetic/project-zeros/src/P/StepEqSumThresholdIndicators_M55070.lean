module
public import P.PairSubspaceProjection_M37875
import P.PairStepEqStepCeil_M56539
import P.MonomialImageLeSupStep_M81807
import P.MonomialImageLeStep_M79461
import P.ExistsChartForParameterFiber_M49694
import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.IntegralMatrixLifts

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem le_nat_cast_iff_ceil_le (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem le_int_cast_iff_ceil_le (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem step_eq_sum_threshold_indicators (q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (0 : M.F) q).step a = deriv_eq_sum_of_weighted_sum fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [subspace_complexity_filtration, coordinate_filtration, IsCompleteFiltration.step_eq_1, Mri_100.shift_step, Mri_100.zero_step, sub_nonpos]

theorem zero_filtration_step_ceil (q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (0 : M.F) q).step a = (subspace_complexity_filtration (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_eq_sum_threshold_indicators, step_eq_sum_threshold_indicators]
  simp only [le_nat_cast_iff_ceil_le a]

theorem scaled_floor_identity (κ : ℝ) (b local_pair_relation : ℕ) (θ x : ℝ) :
    polynomial_scale_function κ b local_pair_relation θ x = (((b : ℤ) * ⌊(x / κ + local_pair_relation + θ) / b⌋ : ℤ) : ℝ) := by
  unfold polynomial_scale_function
  push_cast
  ring

theorem pair_step_eq_sup (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step a = ⨆ t ∈ {t | a ≤ polynomial_scale_function κ b local_pair_relation θ t}, (c.step t).exists_glued_residue_data g q := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Mri_100.comp_step, FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1]

theorem pairing_step_ceil (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step a = (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [pair_step_eq_sup, pair_step_eq_sup]
  simp only [Set.mem_setOf_eq, scaled_floor_identity, le_int_cast_iff_ceil_le a]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses.IntegralMatrixLifts

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem series_step_ceil (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step a = (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  IntegralStepSum.pair_step_eq_step_ceil (IntegralMatrixLifts.zero_filtration_step_ceil q) (IntegralMatrixLifts.pairing_step_ceil c hg hκ b local_pair_relation θ q) a

theorem filtration_top_threshold (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤) {q n : ℕ} (hn : 2 * local_pair_relation ≤ n) (hnq : n ≤ q) :
    pair_subspace_projection q local_pair_relation (n - 2 * local_pair_relation) (paired_model_subobject g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ)))) ≤
      (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
  have h_loc_8506 : κ ≠ 0 := hκ.ne'
  have h_lt_1018 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ polynomial_scale_function κ b local_pair_relation θ t → (c.step t).exists_glued_residue_data g q ≤ (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step x := by
    intro t x hx
    rw [IntegralMatrixLifts.pair_step_eq_sup]
    exact le_iSup₂_of_le t hx le_rfl
  have h_loc_10446 : polynomial_scale_function κ b local_pair_relation θ (-κ * ((local_pair_relation : ℝ) - b)) = b := by
    unfold polynomial_scale_function
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h_loc_8506]
    have h2 : ⌊(-((local_pair_relation : ℝ) - b) + local_pair_relation + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ h_lt_1018]; linarith
      · rw [Int.cast_one, div_lt_iff₀ h_lt_1018]; linarith
    rw [h2]
    push_cast
    ring
  have h_loc_14158 : ∀ x : ℝ, x < 0 → (hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((local_pair_relation : ℝ) - b)) x (by rw [h_loc_10446]; linarith)
    rwa [htop _ le_rfl, PolynomialMatrixAction.glue_const hg, product_top_eq_top] at h
  have h_loc_9611 : ∀ i ∈ pair_prime_index_set local_pair_relation b, i ≤ 2 * local_pair_relation ∧ polynomial_scale_function κ b local_pair_relation θ (κ * ((i : ℝ) - local_pair_relation - θ)) = i := by
    intro i hi
    simp only [pair_prime_index_set, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, valuation_condition_of_analytic_hypotheses⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * local_pair_relation / b) * b := Nat.mul_le_mul_right _ valuation_condition_of_analytic_hypotheses
        _ ≤ 2 * local_pair_relation := Nat.div_mul_le_self _ _
    · unfold polynomial_scale_function
      rw [mul_div_cancel_left₀ _ h_loc_8506]
      have h3 : (((k * b : ℕ) : ℝ) - local_pair_relation - θ + local_pair_relation + θ) / b = (k : ℝ) := by
        rw [div_eq_iff h_lt_1018.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ≤ (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
    show _ ≤ (subspace_complexity_filtration (0 : M.F) q ⊞₂ hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step (n : ℝ)
    rw [Mri_100.sum_step_eq_finset_sup]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_loc_14158 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ pair_prime_index_set local_pair_relation b, ((c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g i).map
      (rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i q) ≤ (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_inv_two_mul_i_le_one, hri⟩ := h_loc_9611 i hi
    have combine_arithmetic_bounds : i ≤ n := norm_inv_two_mul_i_le_one.trans hn
    have blo_104 := FiltrationSubspaces.monomial_image_le_sup_step (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) hg combine_arithmetic_bounds hnq
    have hC := FilteredPolynomialMatrices.monomial_image_le_step ((c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g i) (n - i) q
    have h_ne_zero_1173 : (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ≤ (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (subspace_complexity_filtration (0 : M.F) q).anti (by push_cast [combine_arithmetic_bounds]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q ⊓ (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (power_series_map_of_derivations c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
      show _ ≤ (subspace_complexity_filtration (0 : M.F) q ⊞₂ hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q).step (n : ℝ)
      rw [Mri_100.sum_step_eq_finset_sup]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [combine_arithmetic_bounds]
      linarith
    calc _ ≤ ((subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q) ⊓
          (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (blo_104.trans (le_of_eq (sup_comm _ _))) hC
      _ = (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q ⊓
          (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ h_ne_zero_1173
      _ ≤ _ := sup_le hU hJC
  unfold pair_subspace_projection
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [int_102.Sub.map_le_iff_le_comap_1]
  unfold paired_model_subobject
  refine iSup₂_le fun i hi => ?_
  have norm_inv_two_mul_i_le_one := (h_loc_9611 i hi).1
  rw [← int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.ring_map_comp_compatible,
    PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * local_pair_relation + (2 * local_pair_relation - i) = n - i by omega]
  exact hV i hi

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses
