module

public import P.ResidueDerivationData_M92805
public import P.AffineRelationSystem_M78906
public import P.ArithmeticPlaceHypotheses_M66326
public import P.ExistsConstantOfGaloisMeasure_M24888
public import P.FiniteUnionLeSum_M19182
public import P.LocalExponentSumSubCorrection_M52190
public import P.SpanInsertOnePowMono_M92126
public import P.ExistsMeasureApproximationExponent_M99242

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_exists_galois_ultrascale (w₀ : FlatUltrafilterModel L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (h : ℝ),
      w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisScaleEstimate w c B x sc h') ∧
      ∀ g : FiniteSetWithZeroAndFinset, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.finite_ball_scale_bound c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  exact NumberFieldGalois_3.eventually_exists_galois_ultrascale L w₀ c c' hc

theorem galois_scale_estimate_mono {w : FlatUltrafilterModel L} {c c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hc : c' ≤ c)
    (hx : 1 ≤ x) (hs : GaloisScaleEstimate w c B x sc h) : GaloisScaleEstimate w c' B x sc h := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have ten_101 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) ten_101
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans hs.scale_pow_le_2
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hp2 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 hc
  have continuous_matrix_eq : 1 ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  refine ⟨⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_thirtieth_power, hs.n_eq, hs.linear_count_le_log_cube.trans hinv, hs.prime_estimate_identity, hs.galois_factor_ne_zero,
    ten_101.trans hs.scale_pow_le_2, hp2.trans hs.lower_scale_ge, hp2.trans hs.bound_trans_eq, hs.valuation_identity, ?_, hs.scale_bounds_1, hs.log_scale_le_3, hp2.trans hs.bound_eq_trans,
    (pow_le_pow_right₀ continuous_matrix_eq hc).trans hs.growth_pow_le_lambda⟩, com_125.Field.Quantitative_1.FlatUltrafilterModel.parameter_size_condition.mono w hinv hs.index_condition_1, hs.extension_set_le⟩
  intro P hP
  exact ⟨(hs.thin P hP).1,
    (hs.thin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem galois_approximation_of_small_tau (hH : galois_field_measure_condition L) (c₁ : ℕ) : ∃ c' : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    (sc.T ^ c₁)⁻¹ ≤ sc.e → w.finite_ball_scale_bound c' sc g sc.T → (g.β * sc.T) ^ c' ≤ sc.G →
    sc.τ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal) (q : ℕ) [NeZero q],
      (∀ τ, nonnegative_function_family_bound sc.n (a τ)) → (∀ τ, g.is_ball_bound (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q → 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.scaled_measure_family sc q a) := by
  obtain ⟨cH, h_loc_1738⟩ := hH c₁
  refine ⟨cH + 40, ?_⟩
  intro w sc g h_loc_6344 hW hG hτ h_mem_1684 a q _ ha h_mem_1067 hle height_bound_scaled_monomial h_loc_11213 hq
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨⟨hK, h_loc_12435, h_le_8613, hlo, hΛ, -, -, -⟩, h_loc_22099, extension_size_le⟩ := id hW
  have h_le_1699 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_le_8613
  have h_mem_2083 : 1 < g.β * sc.T := by nlinarith
  have h_loc_7584 : 0 < g.β * sc.T := by linarith
  have h_loc_20596 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_2083.le (by omega)
  have matrix_tuple_value : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_2001 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699.le) _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_le_5005 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_loc_3603 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_le_5005 exists_normalized_moment_derivative) hq
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp tan_101).1 h_loc_3603
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.exists_computable_growth_exponent P hP).2
  have hW' : w.finite_ball_scale_bound cH sc g sc.T := FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w hW pol_110 (by omega)
  have h_le_1486 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_loc_20596 (pow_nonneg hY _)).trans height_bound_scaled_monomial
  have hR : sc.T ^ cH ≤ sc.G := matrix_tuple_value.trans (h_le_2001.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_1699.le (by omega)) matrix_tuple_value (by positivity) (by positivity)
  have h_loc_3106 : w.GeneratedFunctionAlgebra sc.ω := FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds w h_loc_22099
  have hsupp : ∀ scaled_pair_sum m μ, a scaled_pair_sum m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro scaled_pair_sum m μ hμ
    obtain ⟨i, hi, h_loc_12518⟩ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i := by
      by_contra eva_108
      push Not at eva_108
      exact hμ ((h_mem_1067 scaled_pair_sum).2 m μ eva_108)
    obtain ⟨h_arg_5238, h_ne_zero_748⟩ := h_loc_12518
    have hη := g.inv_sq_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_ne_zero_748
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_loc_12435
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_mem_2083 (by omega)
      _ ≤ sc.lo := hlo
  have exists_integral_tuple_of_valuation_bound : ∀ scaled_pair_sum : L ≃ₐ[ℚ] L, Nonempty (w.InvariantPairApproximation sc scaled_pair_sum q (a scaled_pair_sum)) := by
    intro scaled_pair_sum
    obtain ⟨J⟩ := h_loc_1738 w scaled_pair_sum sc g hW' (a scaled_pair_sum) q (ha scaled_pair_sum) (h_mem_1067 scaled_pair_sum) (hle scaled_pair_sum) h_le_1486 hq'
    obtain ⟨J', -⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w J hR hB h_loc_6344 hτ h_loc_6344
    exact ⟨⟨J', h_loc_3106, ha scaled_pair_sum, hle scaled_pair_sum, hsupp scaled_pair_sum, h_loc_11213, hq⟩⟩
  exact ⟨fun scaled_pair_sum => Classical.choice (exists_integral_tuple_of_valuation_bound scaled_pair_sum)⟩

theorem exists_galois_profile_approximation (g : FiniteSetWithZeroAndFinset) {m : ℕ} (f : ℤ → ℕ) (hfm : ∀ i, f i ≤ m)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i < g.K) :
    nonnegative_function_family_bound m (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation f) g.β g.η) ∧ g.is_ball_bound (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation f) g.β g.η) ∧
      ∀ j μ, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation f) g.β g.η j μ ≤ 1 := by
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have h_loc_7018 : ∀ (μ : ℝ), 0 < μ → ∀ i : ℕ,
      μ ∈ g.tendsto_centered_value_log i ↔ ⌈Real.log (μ / g.β) / g.η⌉ = (i : ℤ) + 1 := by
    intro μ hμ i
    have hq : 0 < μ / g.β := div_pos hμ hβ
    rw [Int.ceil_eq_iff, FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc]
    push_cast
    rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη]
    have e1 : g.β * Real.exp (i * g.η) < μ ↔ (i : ℝ) * g.η < Real.log (μ / g.β) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hβ, mul_comm (Real.exp _) g.β]
    have e2 : μ ≤ g.β * Real.exp ((i + 1) * g.η) ↔ Real.log (μ / g.β) ≤ ((i : ℝ) + 1) * g.η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hβ, mul_comm (Real.exp _) g.β]
    rw [e1, e2]
  have h_loc_23289 : ∀ i : ℕ, ∀ μ ∈ g.tendsto_centered_value_log i, 0 < μ := fun i μ hμ =>
    lt_trans (mul_pos hβ (Real.exp_pos _)) hμ.1
  have h_loc_14434 : ∀ j (i : ℕ), ∀ μ ∈ g.tendsto_centered_value_log i,
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation f) g.β g.η j μ = if j < f i then 1 else 0 := by
    intro j i μ hμ
    have h0 := h_loc_23289 i μ hμ
    have hc := (h_loc_7018 μ h0 i).1 hμ
    simp only [RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation, if_pos h0, hc, add_sub_cancel_right]
  have h_lt_504 : ∀ j μ, (∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) → RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation f) g.β g.η j μ = 0 := by
    intro j μ hμ
    unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs with h0 hj
    · exfalso
      set k : ℤ := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      have eq_zero_of_rat_mul_integral : f k ≠ 0 := by omega
      obtain ⟨matrix_comparison_of_local_data, h_le_8571⟩ := hf k eq_zero_of_rat_mul_integral
      have analytic_bound_of_normalizer_reduction : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg matrix_comparison_of_local_data
      refine hμ k.toNat (by omega) ((h_loc_7018 μ h0 k.toNat).2 ?_)
      rw [analytic_bound_of_normalizer_reduction, hk]
      ring
    · rfl
    · rfl
  refine ⟨⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_,
    fun j μ hμ => h_lt_504 j μ hμ⟩, fun j μ => ?_⟩
  · unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (fun k : ℤ => if j < f (k - 1) then (1 : NNReal) else 0)).comp
      (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))
  · unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> simp
  · unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact zero_le _ | omega
  · funext μ
    unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs with h0 hj
    · have := hfm (⌈Real.log (μ / g.β) / g.η⌉ - 1)
      omega
    · rfl
    · rfl
  · rw [h_loc_14434 j i μ hμ, h_loc_14434 j i μ' hμ']
  · unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
    split_ifs <;> simp

