module
public import P.MultiplicityWeight_M91486
public import P.PairStepOfLoc_M33217
public import P.BijectiveResidueActionCriterion_M01689
public import P.WtNonneg_M03723
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
open ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.FiniteSetMeasure_9

structure WeightedUltrascaleParameters (c : ℕ) (Θ : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 h_arg_1311 : ℝ) : Prop where
  ne : Nonempty Λ
  env : RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  two_le_order : sc.T ^ c ≤ (t : ℝ)
  exists_uniform_prime_thresholds : finite_ball_condition w sc h η m 0 (integer_scale η) lo (U + 30 * Real.log sc.T) zc
  exists_group_factorization : NumberFieldApproximationData η f
  valuation_eval_le_one : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (integer_scale η * η) ≤ 1.9
  twice_height_div_le_theta : 2 * h / lam ≤ θ
  norm_theta_le_of_entry_bound : θ ≤ 1 / 8
  scale_pow_le_current_index_1 : 3 ≤ k
  jet_submodule_le : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_height_le_small_pow : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  prime_measure_estimate_pos : 0 < t
  log_node_product_eq_sum : lam = k * (t : ℝ)
  scale_product_le_lambda : 16 * h ≤ lam
  le_of_maximal_lie_bound : (t : ℝ) ≤ h
  scale_power_mul_succ_le : 4 ≤ J
  abs_mul_symplectic_le : J ≤ sc.T
  varpi_sq_eq : ϖ ^ 2 = 10 * Real.log J / J
  varpi_nonneg : 0 ≤ ϖ
  weighted_varpi_le_one : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  zc_nonneg : 0 ≤ zc
  mul_add_le_three_mul : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ h_loc_16945 * Real.log 2
  log_sum_le_mul_log_two : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ h_loc_16945 * Real.log 2
  ceil : h_loc_13620 * Real.log 2 ≤ z
  one_le_z : 1 ≤ z
  valuation_bound_of_transcendental_ratio : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  nat_abs_le_level_bound : (m : ℝ) ≤ Θ
  le_theta : z ≤ Θ
  log_twice_height_le_theta : Real.log (2 * Hn) ≤ Θ
  rat : FiniteIndexData.SeparatedScaleBounds S₀ S₁ hle_112
  error_le_inv_time : hle_112 ≤ sc.T⁻¹
  le_half_scale : h_arg_7959 ≤ S₁ / 2
  add_six_le_fifth_pow : h_arg_7959 + 6 ≤ sc.G ^ 5
  div_sqrt_card_le_theta : h_arg_7959 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  card_mul_le_scale_1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  log_size_le_theta : Real.log S₁ ≤ Θ
  le_inv_sqrt_scale : h_arg_12489 ≤ sc.T ^ (-(1 / 2 : ℝ))
  aux_le_one : h_arg_1311 ≤ 1
  lo_le : lo ≤ 3 * Θ
  root_submonoid_le : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def ultrascale_error_1 (c : ℕ) (sc : RationalUltrascale) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem exists_uniform_window_exponent (hH : com_125.galois_field_measure_condition) (hL : galois_measure_property hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 h_arg_1311 : ℝ},
    WeightedUltrascaleParameters c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 h_arg_1311 →
    ultrascale_idempotent_data w sc h η m f θ Hn J h_loc_16945 h_loc_13620 lo U (S₀ / 10 ^ 10) h_arg_7959 h_arg_12489 h_arg_1311
      (ultrascale_error_1 c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_arg_1311 ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * hle_112 + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * h_arg_12489 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 h_arg_1311 log_terms_le_fractional_powers
  intro s e A D R o ε Uc hs uniform_points_of_dehomogenization weight_difference_bound affine_pullback_mem_of_matrix hA1 hA2 hD h_loc_16272 hR ho ho' hε hε' hUc h_loc_2028 st
  haveI := log_terms_le_fractional_powers.ne
  have env := log_terms_le_fractional_powers.env
  have hη : 0 < η := env.inv_sq_pos
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.exists_small_power_specialization.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_156 : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have polynomial_relation_iff : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans hlo_156 env.exists_small_power_specialization.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) log_terms_le_fractional_powers.rat.power_lower_bound
  have hδr : 0 ≤ hle_112 := le_trans (one_div_nonneg.mpr hS₁) log_terms_le_fractional_powers.rat.inv_scale_le
  have h_le_7489 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) log_terms_le_fractional_powers.rat.power_lower_bound)
  have hΘ : 1 ≤ Θ := le_trans log_terms_le_fractional_powers.one_le_z log_terms_le_fractional_powers.le_theta
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr log_terms_le_fractional_powers.prime_measure_estimate_pos
  have hh : 0 < h := lt_of_lt_of_le ht log_terms_le_fractional_powers.le_of_maximal_lie_bound
  have homogeneous_pred : 0 ≤ lam := by linarith [log_terms_le_fractional_powers.scale_product_le_lambda]
  have h_loc_6340 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_loc_3903
  have ten_101 : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have h_lt_904 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) h_lt_904) (Real.sqrt_nonneg _)
  have h_le_6175 : 0 ≤ Real.log Hn := by
    have wed_100 := log_terms_le_fractional_powers.nodes ⟨0, by have := log_terms_le_fractional_powers.scale_pow_le_current_index_1; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := log_terms_le_fractional_powers.scale_pow_le_current_index_1; omega⟩ : ℝ) := by exact_mod_cast wed_100.1
    exact Real.log_nonneg (le_trans h1 wed_100.2)
  have hfl := log_terms_le_fractional_powers.floor
  have h_loc_16115 := log_terms_le_fractional_powers.log_sum_le_mul_log_two
  have h_loc_15467 := h_loc_2028
  push_cast at hfl h_loc_16115 h_loc_15467
  have hm : ∀ α : Λ × Fin (m + 1), h_loc_16945 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_loc_13620 := fun α =>
    affine_pullback_mem_of_matrix α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), h_loc_16945 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_loc_13620 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 exc_100.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 exc_100.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), h_loc_16945 - 1 ≤ (shifted_index_sequence e s α.2 : ℝ) ∧ (shifted_index_sequence e s α.2 : ℝ) ≤ h_loc_13620 := by
    intro α
    have hα := hm α
    unfold shifted_index_sequence
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub uniform_points_of_dehomogenization]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := affine_pullback_mem_of_matrix (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (h_loc_16945 - 1) * Real.log 2 ≤ shifted_index_sequence e s α.2 * Real.log 2 ∧
      shifted_index_sequence e s α.2 * Real.log 2 ≤ h_loc_13620 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 exc_100.le, mul_le_mul_of_nonneg_right (hlm α).2 exc_100.le⟩
  obtain ⟨h_loc_15316, hqa⟩ := indexed_exponent_update (Λ := Λ) s hs uniform_points_of_dehomogenization
  haveI : ∀ α, NeZero ((endpoint_order_map m s hs Λ).skew_adjoint_of_hermitian_contraction 2 (indexed_exponent m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((indexed_exponent m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_nat_cast_two_pow _
  have h_loc_3195 : ∀ α : Λ × Fin (m + 1), Real.log (((endpoint_order_map m s hs Λ).skew_adjoint_of_hermitian_contraction 2 (indexed_exponent m e) α : ℕ) : ℝ) =
      shifted_index_sequence e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact log_nat_cast_two_pow _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have h_loc_1195 : CubicSplittingHeightData sc h η m 0 (integer_scale η) (endpoint_order_map m s hs Λ) (shifted_multiplicity m f) A (indexed_exponent m e) 2 ν Hn J ϖ lam t :=
    { exists_small_power_specialization := env.exists_small_power_specialization
      inv_sq_pos := hη
      le_auxiliary_bound := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      generated_subring_le := hA2
      valuation_eval_le_one := fun α j => by
        unfold shifted_multiplicity
        have := log_terms_le_fractional_powers.valuation_eval_le_one α.1 j
        omega
      nat_abs_le_level_bound := log_terms_le_fractional_powers.m_le_n
      energy_gap_le_perturbed_norm_sq := fun π j => lifted_family_apply s hs f π j
      ok := fun α => indexed_root_affine_system hη hA2 log_terms_le_fractional_powers.exists_group_factorization log_terms_le_fractional_powers.valuation_eval_le_one α
      zero_le_zero_eq := le_refl 0
      ratio := log_terms_le_fractional_powers.ratio
      val_111 := h_loc_15316
      primrec_two_pow_1 := fun α => ⟨e α.2, rfl⟩
      truncated_coefficient_le := le_refl 2
      scale_pow_le_current_index_1 := log_terms_le_fractional_powers.scale_pow_le_current_index_1
      jet_submodule_le := log_terms_le_fractional_powers.jet_submodule_le
      inj := log_terms_le_fractional_powers.inj
      nodes := log_terms_le_fractional_powers.nodes
      log_height_le_small_pow := log_terms_le_fractional_powers.log_height_le_small_pow
      prime_measure_estimate_pos := log_terms_le_fractional_powers.prime_measure_estimate_pos
      log_node_product_eq_sum := log_terms_le_fractional_powers.log_node_product_eq_sum
      scale_product_le_lambda := log_terms_le_fractional_powers.scale_product_le_lambda
      le_of_maximal_lie_bound := log_terms_le_fractional_powers.le_of_maximal_lie_bound
      field_tower_derivation_property_of_uniformity := fun π => by
        obtain ⟨hu, hl⟩ := adjacent_level_coordinates (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [indexed_exponent] using weight_difference_bound
      scale_power_mul_succ_le := log_terms_le_fractional_powers.scale_power_mul_succ_le
      abs_mul_symplectic_le := log_terms_le_fractional_powers.abs_mul_symplectic_le
      varpi_nonneg := log_terms_le_fractional_powers.varpi_nonneg
      varpi_sq_eq := log_terms_le_fractional_powers.varpi_sq_eq }
  have hlo_200 : 0 ≤ multiplicity_weight η m f s := Finset.sum_nonneg fun ℓ _ => wt_nonneg _ hη _ _ _
  have level_ne_one : 0 ≤ multiplicity_weight η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => wt_nonneg _ hη _ _ _
  have hsum : (∑ π : Λ, ((RootEnumerationCertificate.exists_refined_invariant_approximation (shifted_multiplicity m f ((endpoint_order_map m s hs Λ).up π))).wt η m 0 (integer_scale η) -
      (RootEnumerationCertificate.exists_refined_invariant_approximation (shifted_multiplicity m f ((endpoint_order_map m s hs Λ).lo π))).wt η m 0 (integer_scale η))) =
      multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s := by
    unfold multiplicity_weight
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := adjacent_level_coordinates (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (h_arg_1311 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [homogeneous_pred, hh]) (Real.rpow_nonneg (by linarith only [pol_110]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg homogeneous_pred (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) h_lt_904) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have h_le_8727 : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (h_arg_1311 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) homogeneous_pred
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left ten_101 hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) ten_101))
  have h_le_3096 : D + endpoint_scale_bound sc h η m 0 (integer_scale η) (endpoint_order_map m s hs Λ) (shifted_multiplicity m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s) * Real.log 2 +
        ultrascale_error_1 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_arg_1311 ϖ t S₀ S₁ := by
    unfold endpoint_scale_bound ultrascale_error_1
    rw [hsum]
    push_cast
    linarith [hX]
  have h_loc_23078 : (A : ℝ) * h * (multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s) * Real.log 2 ≤
      h * multiplicity_weight η m f (s + 1) * Real.log 2 := by
    have h_loc_3500 : (A : ℝ) * (multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s) ≤ multiplicity_weight η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) hlo_200, mul_le_mul_of_nonneg_right hA level_ne_one]
    have := mul_le_mul_of_nonneg_left h_loc_3500 (mul_nonneg hh.le exc_100.le)
    nlinarith [this]
  have h_loc_4634 : R ≤ h_arg_7959 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) h_le_7489
    linarith
  have h_loc_5105 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right h_loc_4634 (Real.sqrt_nonneg _)) log_terms_le_fractional_powers.div_sqrt_card_le_theta
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((indexed_exponent m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have h_loc_9582 : ∀ α : Λ × Fin (m + 1), Real.log ((indexed_exponent m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, log_terms_le_fractional_powers.ceil]
  have h_loc_102 : ∀ α : Λ × Fin (m + 1), Real.log (((endpoint_order_map m s hs Λ).skew_adjoint_of_hermitian_contraction 2 (indexed_exponent m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [h_loc_3195 α]; linarith [(hba α).2, log_terms_le_fractional_powers.ceil]
  have h21 : D + endpoint_scale_bound sc h η m 0 (integer_scale η) (endpoint_order_map m s hs Λ) (shifted_multiplicity m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [h_le_3096, h_loc_16272, h_loc_23078]
  have h_loc_12469 : ∀ α : Λ × Fin (m + 1), Real.log ((indexed_exponent m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have h_loc_8971 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := affine_pullback_mem_of_matrix 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ h_loc_13620 by linarith [h0.2]) exc_100.le
    linarith [log_terms_le_fractional_powers.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ten_101 (Nat.cast_nonneg k))
      log_terms_le_fractional_powers.varpi_nonneg) log_terms_le_fractional_powers.weighted_varpi_le_one
  have h_loc_14523 : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((indexed_exponent m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((endpoint_order_map m s hs Λ).skew_adjoint_of_hermitian_contraction 2 (indexed_exponent m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [h_loc_3195 α]; linarith [(hba α).1]⟩
  have h_le_2910 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((indexed_exponent m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : finite_ball_condition w sc h η m 0 (integer_scale η) lo (Uc + 30 * Real.log sc.T) zc := finite_ball_condition.mono (by linarith) log_terms_le_fractional_powers.exists_uniform_prime_thresholds
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ pol_110 (Nat.le_succ c)) log_terms_le_fractional_powers.two_le_order
  have h_loc_14483 : RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := RationalMatrixAlgebraConditions.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, h_loc_18341⟩ := hc h_loc_1195 h_loc_14483 htc hsup log_terms_le_fractional_powers.twice_height_div_le_theta log_terms_le_fractional_powers.norm_theta_le_of_entry_bound log_terms_le_fractional_powers.zc_nonneg h7 h_loc_9582 h_loc_102
    log_terms_le_fractional_powers.one_le_z log_terms_le_fractional_powers.valuation_bound_of_transcendental_ratio log_terms_le_fractional_powers.nat_abs_le_level_bound log_terms_le_fractional_powers.le_theta h_loc_5105 log_terms_le_fractional_powers.log_twice_height_le_theta log_terms_le_fractional_powers.rat log_terms_le_fractional_powers.error_le_inv_time
    (by linarith [log_terms_le_fractional_powers.le_half_scale]) log_terms_le_fractional_powers.card_mul_le_scale_1 hD h21 ho (by linarith [log_terms_le_fractional_powers.le_inv_sqrt_scale]) hε
    (le_trans hε' log_terms_le_fractional_powers.aux_le_one) h_loc_12469 h_loc_8971 log_terms_le_fractional_powers.mul_add_le_three_mul (by linarith [log_terms_le_fractional_powers.root_submonoid_le]) (by linarith [log_terms_le_fractional_powers.add_six_le_fifth_pow]) log_terms_le_fractional_powers.log_size_le_theta
    Fintype.card_pos h32 h_loc_14523 log_terms_le_fractional_powers.lo_le h_le_2910 st
  obtain ⟨s₂, hs₂⟩ := RationalBoxApproximation.mono
    (D' := D + A * h * (multiplicity_weight η m f (s + 1) - multiplicity_weight η m f s) * Real.log 2 +
      ultrascale_error_1 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_arg_1311 ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * hle_112 + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) h_le_3096 le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right ten_101 hY]) s'
  obtain ⟨s₃, hs₃⟩ := rational_box_approximation_cast hqa s₂ (root_window_weight h η (scale_root_certificates_2 (A - 2 * θ) (indexed_root_certificate m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact residue_condition_mono (by linarith) (by linarith [log_terms_le_fractional_powers.le_inv_sqrt_scale]) (h_loc_18341 δ hδ)

structure UltrafilterWindowBounds (c : ℕ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 : ℝ) : Prop where
  inv_sq_pos : 0 < η
  lo_nonneg : 0 ≤ lo
  mul_add_le_three_mul : zc ≤ lo
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc
  linear_count_le_log_cube : sc.e ≤ (sc.T ^ c)⁻¹
  exists_uniform_prime_thresholds : finite_ball_condition w sc h η m 0 (integer_scale η) lo (U + 30 * Real.log sc.T) zc
  exists_group_factorization : NumberFieldApproximationData η f
  valuation_eval_le_one : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ h_loc_16945 * Real.log 2
  ceil : h_loc_13620 * Real.log 2 ≤ z
  one_le_z : 1 ≤ z
  valuation_bound_of_transcendental_ratio : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : FiniteIndexData.SeparatedScaleBounds S₀ S₁ hle_112
  le_half_scale : h_arg_7959 ≤ S₁ / 2
  card_mul_le_scale_1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  root_submonoid_le : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem exists_ultrafilter_window_constant : ∃ c : ℕ, ∀ {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 : ℝ},
    UltrafilterWindowBounds c w sc h η m f lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 →
    ultrascale_matrix_condition w sc h η m f h_loc_16945 h_loc_13620 lo U (S₀ / 10 ^ 10) h_arg_7959 h_arg_12489 (S₁ ^ 6 * Real.log S₀) hle_112 (2 * hle_112) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.residue_family_parameter_bound
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ hle_112 h_loc_16945 h_loc_13620 h_arg_7959 h_arg_12489 log_terms_le_fractional_powers
  intro e₀ e A D R o ε Uc affine_pullback_mem_of_matrix he₀ hA hD h_loc_16272 hR ho ho' hUc h_loc_2028 st
  have hη : 0 < η := log_terms_le_fractional_powers.inv_sq_pos
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) log_terms_le_fractional_powers.exists_small_power_specialization.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_5334 : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) log_terms_le_fractional_powers.rat.bound_refl)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) log_terms_le_fractional_powers.rat.power_lower_bound
  have hδr : 0 ≤ hle_112 := le_trans (one_div_nonneg.mpr hS₁) log_terms_le_fractional_powers.rat.inv_scale_le
  have h_loc_6184 : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) h_loc_5334
  have h_loc_6340 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_loc_3903
  have hlo := log_terms_le_fractional_powers.lo_nonneg
  have h_le_6291 : 0 ≤ h_loc_13620 := by
    have h0 := affine_pullback_mem_of_matrix 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have h_le_647 : 0 ≤ h_loc_13620 * Real.log 2 := mul_nonneg h_le_6291 exc_100.le
  have h_le_4545 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), h_loc_16945 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_loc_13620 := fun α =>
    affine_pullback_mem_of_matrix α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), h_loc_16945 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ h_loc_13620 := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), h_loc_16945 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_loc_13620 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 exc_100.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 exc_100.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), h_loc_16945 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ h_loc_13620 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 exc_100.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 exc_100.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((indexed_exponent m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_nat_cast_two_pow _
  have h_loc_6827 : ∀ α : Λ × Fin (m + 1), Real.log ((indexed_exponent m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => log_nat_cast_two_pow _
  have hq : adjusted_moduli (scale_root_certificates_2 A (indexed_root_certificate m f)) (indexed_exponent m e) (indexed_exponent m (Function.update e 0 e₀)) =
      indexed_exponent m (Function.update e 0 e₀) := by
    funext α
    unfold adjusted_moduli
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (scaled_root_certificate_at_zero log_terms_le_fractional_powers.valuation_eval_le_one A α h0)
      simp only [indexed_exponent, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (adjusted_moduli (scale_root_certificates_2 A (indexed_root_certificate m f)) (indexed_exponent m e) (indexed_exponent m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold adjusted_moduli
      split_ifs <;> infer_instance
  obtain ⟨s', -, h_loc_18341⟩ := hc (k₀ := 0) (k₁ := integer_scale η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := scale_root_certificates_2 A (indexed_root_certificate m f)) (q := indexed_exponent m e) (indexed_exponent m (Function.update e 0 e₀)) log_terms_le_fractional_powers.exists_small_power_specialization log_terms_le_fractional_powers.linear_count_le_log_cube
    (finite_ball_condition.mono (by linarith) log_terms_le_fractional_powers.exists_uniform_prime_thresholds) (fun α => indexed_root_affine_system hη hA log_terms_le_fractional_powers.exists_group_factorization log_terms_le_fractional_powers.valuation_eval_le_one α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, log_terms_le_fractional_powers.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, log_terms_le_fractional_powers.ceil]) log_terms_le_fractional_powers.one_le_z log_terms_le_fractional_powers.valuation_bound_of_transcendental_ratio log_terms_le_fractional_powers.rat
    (by linarith [log_terms_le_fractional_powers.le_half_scale]) log_terms_le_fractional_powers.card_mul_le_scale_1 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) h_le_4545 log_terms_le_fractional_powers.mul_add_le_three_mul (by linarith [log_terms_le_fractional_powers.root_submonoid_le])
    (fun α => ⟨by rw [h_loc_6827 α]; linarith [(hb₂ α).1, log_terms_le_fractional_powers.floor], by rw [h_loc_6827 α]; linarith [(hb₂ α).2, log_terms_le_fractional_powers.ceil]⟩)
    (fun α => by rw [h_loc_6827 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := rational_box_approximation_cast hq s' (root_window_weight h η (scale_root_certificates_2 A (indexed_root_certificate m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (h_loc_18341 δ hδ)⟩

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
