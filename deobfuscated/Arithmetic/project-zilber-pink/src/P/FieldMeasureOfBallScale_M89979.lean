module
public import P.UltrafilterGaloisBounds_M67883
public import P.GaloisFieldMeasureCondition_M09036
public import P.InvariantPairApproximation_M30483
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ball_bound_change_scale {g : FiniteSetWithZeroAndFinset} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.is_ball_bound a) : (finite_ball_data_1 g T).is_ball_bound a := by
  obtain ⟨h1, h2⟩ := h
  have disjoint_span_image_1 : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.tendsto_centered_value_log i → μ ∉ g.tendsto_centered_value_log j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.inv_sq_pos.le)) g.beta_condition.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases h_loc_21171 : i < g.K
  · exact h1 m i h_loc_21171 μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.tendsto_centered_value_log i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => disjoint_span_image_1 (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem field_measure_of_ball_scale (hH : galois_field_measure_condition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : FlatUltrafilterModel L) (sc sc₂ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g → sc.T⁻¹ ≤ g.η →
        ultrascale_ball_condition_1 w sc sc₂ g c₂ cF →
        ∃ sc₁ : RationalUltrascale, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (scaled_pair_sum : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a →
            (finite_ball_data_1 g sc.T).is_ball_bound a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.InvariantPairApproximation sc₁ scaled_pair_sum q a, ∀ X, siegel_uniformization_1 X → w.WeightedFiberEstimate (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, polynomial_relation_iff⟩, -, ⟨-, h_arg_13998, h_arg_4192⟩, h_arg_13999, h_le_3281, h_le_389⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, h_loc_22088, h_le_6179, h_mem_1573, h_arg_14349, h_loc_5707, h_arg_13910⟩, -, h_arg_7553, extension_size_le⟩ := hR
  obtain ⟨⟨-, hK2, h_arg_217, -, h_le_3419, -⟩, -⟩ := h_le_389
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_629 : sc.T ≤ sc₂.T := by rw [polynomial_relation_iff]; exact le_self_pow₀ pol_110 (by norm_num)
  have h_loc_17915 : (100 : ℝ) ≤ sc₂.T := sc₂.hundred_le_thirtieth_power
  have h_loc_10096 : (1 : ℝ) ≤ sc₂.T := by linarith
  have h_loc_24895 : (0 : ℝ) < sc₂.T := by linarith
  have h_loc_17287 : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [polynomial_relation_iff, ← pow_mul]
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_3815 : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_21101 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_le_1699 h_loc_10096
  have h_loc_24670 : (1 : ℝ) < g.β * sc₂.T := h_loc_3815.trans_le (le_mul_of_one_le_right h_ne_zero_1056.le h_loc_10096)
  have h_loc_2535 : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, polynomial_relation_iff]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
  have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [h_loc_17287]; exact pow_le_pow_right₀ pol_110 (by omega)))
  have h_le_4398 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ h_loc_10096 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_le_1699))
  have h_le_1166 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ h_loc_24895 (le_self_pow₀ h_loc_10096 (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact h_arg_4192
  have h_le_8546 : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (h_loc_2535 _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_loc_8098 (by omega)
        _ ≤ sc.ω.Λ := h_mem_1573
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos he1) 20
        _ ≤ sc.ω.Λ := sc.bound_trans_eq
  obtain ⟨sc₁, h_loc_14336, h_loc_17953, h_arg_6609, h_loc_18984, h_loc_24037, h_arg_2089, h_loc_7839, h_le_5345⟩ : ∃ sc₁ : RationalUltrascale, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent,
       one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans h_le_629, hundred_le_thirtieth_power := h_loc_17915, cubic_splitting_bound := h_le_4398,
       ramification_index_pos := by positivity, linear_count_le_log_cube := h_le_1166, tau_pos := sc₂.tau_pos, tau_eq_1 := hτ_le, bound_trans_eq := h_le_8546 },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨h_loc_14336, h_loc_17953, h_arg_6609, h_loc_18984⟩, h_loc_24037, h_arg_2089, h_loc_7839, by rw [h_loc_7839]; exact he1, by rw [h_le_5345]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [h_le_5345, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_loc_10096 (by norm_num)) hne_106
        _ ≤ sc₂.G := h_arg_13999
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ h_le_1699 (by omega)) (pow_le_pow_right₀ h_loc_10096 (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := h_le_3281
  · have := RationalUltrascale.log_scale_ratio_le_1 sc₁
    rwa [h_loc_24037] at this
  intro scaled_pair_sum a q _ ha h_mem_1067 hle height_bound_scaled_monomial hq
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hc1 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (extension_size_le.trans h_le_629))
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_le_5005 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_loc_3603 : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left h_le_5005 exists_normalized_moment_derivative) hq
  have h_mem_1528 : 0 ≤ sc.Y := by linarith [RationalUltrascale.seven_le_scale sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [h_loc_24037]; exact (Real.log_le_iff_le_exp tan_101).1 h_loc_3603
  have h_le_1486 : sc₁.Y ^ sc₁.n * ((finite_ball_data_1 g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [h_loc_18984, h_loc_17953, h_loc_24037]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_21101 (by omega)) (pow_nonneg h_mem_1528 _)) height_bound_scaled_monomial
  have h_le_1561 : sc₂.T ^ c ≤ sc.T ^ c' := by rw [h_loc_17287]; exact pow_le_pow_right₀ pol_110 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) h_le_1561
  have hW : w.finite_ball_scale_bound c sc₁ (finite_ball_data_1 g sc.T) sc₁.T := by
    simp only [FlatUltrafilterModel.finite_ball_scale_bound, AdmissibleScale, h_loc_24037, h_arg_6609, h_loc_14336, h_loc_18984]
    refine ⟨⟨hK2, h_arg_217, h_le_1561.trans h_loc_22088, (h_loc_2535 c).trans ((pow_le_pow_right₀ h_loc_8098 (by omega)).trans h_le_6179),
      (h_loc_2535 c).trans ((pow_le_pow_right₀ h_loc_8098 (by omega)).trans h_mem_1573), h_arg_14349, ?_, h_arg_13910⟩,
      FlatUltrafilterModel.parameter_size_condition.mono w hζ h_arg_7553, extension_size_le.trans h_le_629⟩
    intro P hP
    obtain ⟨h1, h2⟩ := h_loc_5707 P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w scaled_pair_sum sc₁ (finite_ball_data_1 g sc.T) hW a q (by rw [h_loc_17953]; exact ha) h_mem_1067 hle h_le_1486 hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [h_loc_24037, h_loc_7839])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [h_arg_2089, h_loc_24037, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact h_arg_4192
  have hme_102 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ h_loc_10096 (by omega)).trans (le_mul_of_one_le_left (by positivity) h_le_1699)
  obtain ⟨h_loc_8722, h_loc_2754⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [h_loc_24037, h_le_5345]; exact le_max_of_le_right hme_102)
    (by rw [h_loc_24037, h_le_5345]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h_loc_10096 (by omega)) h_ne_zero_1056.le)) he hτ he
  obtain ⟨h_arg_5179, h_mem_1368⟩ := com_125.Field.Quantitative_1.FlatUltrafilterModel.EquivariantApproximation.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [h_loc_24037]; exact pow_le_pow_right₀ h_loc_10096 (by omega))
    (by rw [h_loc_24037]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_10096 (by omega)) h_ne_zero_1056.le) he le_rfl he
  have h_le_359 : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact h_le_3419
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_loc_12518⟩ : ∃ i < (finite_ball_data_1 g sc.T).K, μ ∈ (finite_ball_data_1 g sc.T).tendsto_centered_value_log i := by
      by_contra eva_108
      push_neg at eva_108
      exact hμ (h_mem_1067.2 m μ eva_108)
    obtain ⟨h_arg_5238, h_ne_zero_748⟩ := h_loc_12518
    rw [h_arg_6609]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
      calc (1 : ℝ) < g.β := h_loc_3815
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right h_ne_zero_1056.le e1
        _ < μ := h_arg_5238
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_ne_zero_748
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.inv_sq_pos.le)).trans h_arg_217) h_ne_zero_1056.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ h_loc_24670 (by omega)
        _ ≤ sc.lo := h_le_359
  have h_loc_11213 : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [h_loc_18984, h_loc_17953, h_arg_2089]
    have hlo_156 : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have h_le_8580 : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left h_loc_24895.le h_le_1699
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right h_le_8580 (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ h_loc_21101 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul h_arg_13998 height_bound_scaled_monomial (by positivity) sc₂.tau_pos.le
  refine ⟨{ toEquivariantApproximation := h_loc_8722, generated_algebra_of_ideal_bounds := by rw [h_loc_14336]; exact com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w h_arg_7553,
            concatenate_intervals := by rw [h_loc_17953]; exact ha, le_one := hle, supp := hsupp, «hat» := h_loc_11213,
            measure_eq_1 := by rw [h_loc_24037]; exact hq }, fun X hX => ?_⟩
  show w.WeightedFiberEstimate (h_loc_8722.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [h_loc_2754, ← h_mem_1368]
  exact h_arg_5179.approx X hX

end com_125.Field.Quantitative_1.subspace_bound_condition
