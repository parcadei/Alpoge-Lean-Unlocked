module

public import P.ExistsUniformEndpointScaleExponent_M64863
public import P.BoundedFiltrationSmul_M70658
public import P.RationalBoxApproximation_M51188
public import P.ShiftedIndexInjective_M11089
public import P.ArithmeticScaleBounds_M90874
public import P.ExistsGaloisWeightThreshold_M55906
public import P.ResidueConditionMono_M52460
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.FamilyBoundComponent_M59124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

def prime_measure_error (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem prime_endpoint_reduction (hS : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] [Nonempty σ]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε),
    ∀ X₀ : characteristic_locus → Box q, siegel_uniformization_1 X₀ →
      ∃ D' : weighted_atlas_transform.Data_1 w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.uniform_polynomial_criterion ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, com_125.valuation_neighborhood_condition ℓ D'.exi_107 u p ≤
          prime_measure_error c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.int_100 (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.exi_107.exi_113 ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (prime_measure_error c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨complex_of_rooted_direction_system, hcx⟩ := exists_matrix_family_exponent hS
  obtain ⟨ce, hce⟩ := BlockNormalForm.exact hS
  obtain ⟨cn, uniform_point_valuation_bound⟩ := FiniteFiltrationBounds.exists_galois_weight_threshold hS
  obtain ⟨cs, hcs⟩ := exists_uniform_endpoint_scale_exponent (complex_of_rooted_direction_system + ce + cn + 1)
  refine ⟨5 * (complex_of_rooted_direction_system + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz h_arg_13508 h_loc_10017 h_arg_11523 s X₀ h_le_5730
  set c' := complex_of_rooted_direction_system + ce + cn + 1 with hc'
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := hH.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := le_trans hme_102 hE.cubic_splitting_bound
  have hh : 0 < h := lt_of_lt_of_le one_pos h_le_3732
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) := le_trans hme_102 htc
  have h_loc_21032 : (1 : ℝ≥0) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_4605 : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) continuous_matrix_eq_2
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have h_loc_22210 : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) continuous_matrix_eq_2 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have lift_compatibility_1 : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans continuous_matrix_eq_2 sc.cubic_splitting_bound)
  clear continuous_matrix_eq_2
  have h_le_6099 : 12 ≤ Θ := by
    have hlo_156 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.scaled_log_sq_le
    linarith
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by
    have h3 := hH.scale_pow_le_current_index_1
    have wed_100 := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast wed_100.1) wed_100.2
  have h_le_5278 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) h_loc_3903
  have h_loc_18642 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, h_loc_2635, hG, hCS, hQb, blo_104⟩ :=
    hcs hH (RationalMatrixAlgebraConditions.mono (by omega) hE) hSup h_loc_18642 hlo hU' hUT h_loc_5617
  haveI := hQ
  let lift_period_matrix : ∀ α, w.InvariantPairApproximation sc (Q α) (root_window_weight h η (root_certificate_family A f) α) := fun α => (blo_104 α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have prime_measure_eq_4 : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) h_loc_22210)
  have h_loc_22045 : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    exact_mod_cast Nat.le_floor (hH.jet_submodule_le.trans h1)
  have h_lt_1086 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, root_window_weight h η (root_certificate_family A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ eva_108
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ eva_108
    rw [Finset.mem_Ico] at hi
    have hb := NonnegativeExponential.scale_mem_bounds (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith [hH.scale_power_mul_succ_le]
  have weight_difference_bound : BlockNormalForm.multiplicity_scale_condition e q 1 J := fun π => by
    have h1 := hH.field_tower_derivation_property_of_uniformity π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_5617 h_loc_16021) (Nat.cast_nonneg _)
    linarith
  have h_le_2350 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) h_arg_11523
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_7941 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have h_le_4147 : (m : ℝ) ≤ 12 * Θ := by linarith
  have h_le_3524 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.log_scale_1]
  have h_le_7332 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) h_loc_22210
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) h_loc_5617
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow adj_101] at h1
    have := hE.scaled_log_sq_le
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have h_loc_6692 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have h_ne_zero_368 := hCS.measure_family α₀
    have h_le_6454 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(com_125.RationalUltrascale.rational_ultrascale_bounds sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) h_le_6454) h_ne_zero_368
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have hlo_200 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left hlo_200 (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [h_le_7941 α₀]
  have h_ne_zero_1223 : ∀ u : Fin k', NonnegativeExponential.integer_scale_index_1 Hn u ≠ 0 ∧ NonnegativeExponential.integer_scale_index_1 Hn u ≠ 1 :=
    fun u => by
      have := NonnegativeExponential.two_le_shifted_index h_loc_5617 u
      omega
  have h_le_558 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.scale_product_le_lambda
    rw [hH.log_node_product_eq_sum] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have continuous_matrix_eq : 1 ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
    have h_le_6588 : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le pol_110) (le_self_pow₀ h_loc_16353 (by omega))) hE.bound_eq_trans
    have h_le_4013 : (t : ℝ) ≤ sc.G := le_trans hH.le_of_maximal_lie_bound h_le_6588
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.cubic_splitting_bound
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ continuous_matrix_eq (by omega)
      _ ≤ sc.ω.Λ := hE.power_bound
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with h_loc_15028
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [h_loc_15028]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_le_389 : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have h_le_4013 : (t : ℝ) ≤ sc.G := by
      have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
      exact le_trans hH.le_of_maximal_lie_bound (le_trans (le_trans (le_mul_of_one_le_right hh.le pol_110)
        (le_self_pow₀ h_loc_16353 (by omega))) hE.bound_eq_trans)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right h_le_4013 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans lift_compatibility_1 (le_self_pow₀ continuous_matrix_eq (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left lift_compatibility_1 (by positivity)
    rw [h_loc_15028]
    push_cast
    linarith
  obtain ⟨transform_bivariate, h_loc_2606, h_le_487, hDz⟩ := hcx c' (by omega) w sc g h_loc_2635 hG e (root_window_weight h η (root_certificate_family A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS lift_period_matrix (NonnegativeExponential.integer_scale_index_1 Hn) (NonnegativeExponential.shifted_index_injective Hn)
    (fun u => NonnegativeExponential.abs_shifted_index_le h_loc_5617 u) t h_loc_21032 Rx hR1 h_le_389 X₀ h_le_5730
  obtain ⟨h_loc_11950, hlo_133⟩ := hce c' (by omega) w sc g h_loc_2635 hG e (root_window_weight h η (root_certificate_family A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.scale_power_mul_succ_le]) weight_difference_bound (12 * Θ) h_le_4147
    h_le_7941 h_le_3524 h_le_7332 h_loc_6692 lift_period_matrix (NonnegativeExponential.integer_scale_index_1 Hn) (NonnegativeExponential.shifted_index_injective Hn) prime_measure_eq_4 h_loc_22045
    (fun u => NonnegativeExponential.abs_shifted_index_le h_loc_5617 u) h_ne_zero_1223 t h_loc_21032 hH.le_of_maximal_lie_bound h_le_558 hΛ X₀ h_le_5730 transform_bivariate h_loc_2606
    (fun u => by rw [h_le_487 u]; exact ⟨hR1, h_le_389⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.varpi_sq_eq]
    exact Real.sqrt_sq hH.varpi_nonneg
  have hlo_101 : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ prime_measure_error (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (NonnegativeExponential.valuation_derivation_change_le h_le_6099 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.varpi_nonneg adj_101)
  refine ⟨transform_bivariate, fun v => ?_, fun ℓ p => hlo_101 _ (h_loc_11950 ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (NonnegativeExponential.integer_scale_index_1 Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (NonnegativeExponential.lt_shifted_index Hn u)
    have eva_108 : ν v ≠ NonnegativeExponential.integer_scale_index_1 Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have h_loc_12655 : ((ν v : ℤ) : ℚ) - (NonnegativeExponential.integer_scale_index_1 Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast eva_108
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_loc_2606 u]
    simp [gal_200]
    first
      | exact eva_108
      | (intro h0; apply h_loc_12655; linarith)
      | (intro h0; apply eva_108; linarith)
      | (intro h0; apply eva_108; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (NonnegativeExponential.integer_scale_index_1 Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have h_loc_5731 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have h_loc_23091 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have eva_108 : ∀ u : Fin k', ν v ≠ NonnegativeExponential.integer_scale_index_1 Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (NonnegativeExponential.lt_shifted_index Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := hlo_101 _ (hlo_133 (ν v) h_loc_23091 eva_108)
    have d1 : dist ((e.int_100 (ν v) s.y).Y X₀) ((e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (FiniteIndexData.SquareCornerBounds.square_corner_bounds_map 1 _ (FiniteIndexData.SquareCornerBounds.exi_108 _ s.mab_100)) X₀ h_le_5730
    have d2 := uniform_point_valuation_bound c' (by omega) w sc g h_loc_2635 hG e (root_window_weight h η (root_certificate_family A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS lift_period_matrix
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.scale_power_mul_succ_le hH.field_tower_derivation_property_of_uniformity hH.varpi_sq_eq hH.varpi_nonneg X₀ h_le_5730
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have h_loc_7073 : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ h_loc_7073, one_mul]
    have exi_200 := dist_triangle4 (t • (e.int_100 (ν v) s.y).Y X₀)
      (t • (e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X₀)
      (t • (BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • transform_bivariate.exi_107.exi_113 ((ν v : ℚ), (1 : ℚ)))
    have e1 := Ari_102.MetricCone.dist_smul_smul t ((e.int_100 (ν v) s.y).Y X₀)
      ((e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X₀)
    have e2 := Ari_102.MetricCone.dist_smul_smul t ((e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X₀)
      ((BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀)
    have spe_100 : dist (t • (BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • transform_bivariate.exi_107.exi_113 ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (transform_bivariate.exi_107.exi_113 ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (BlockNormalForm.box_siegel_family_1 e (fun α => (lift_period_matrix α).toEquivariantApproximation.toInv_100) (ν v) q).Y X₀) := by
      rw [hC, Ari_102.MetricCone.dist_smul_smul, dist_comm]
      simp
    rw [e1, e2, spe_100] at exi_200
    have exc_101 : (0 : ℝ) ≤ t := t.2
    have evr_100 := mul_le_mul_of_nonneg_left d1 exc_101
    have blm_100 := mul_le_mul_of_nonneg_left d2 exc_101
    have def_100 := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 h_loc_5731)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (prime_measure_error (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (prime_measure_error (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
