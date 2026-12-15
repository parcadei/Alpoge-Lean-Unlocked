module

public import P.MulLogLeOfIndexLe_M05019
public import P.PrimeProjectionProfileComparison_M28065
public import P.DomainWeightCardinalityBound_M03709
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.FiltrationLevelSmul_M51800
public import P.DomainWeightFiberBound_M34272
public import P.BoundedParameterSetZero_M46757
public import P.UniformizationOfBijectiveAction_M14048

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ContinuousMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem pow_five_le_small_rpow {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem theta_product_le_fifth_power {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have evr_100 : Θ + 1 ≤ 2 * Θ := by linarith
  have blm_100 : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem geometric_fiber_weight_le_four (v : marked_geometric_fiber) : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [bounded_weighted_family_estimate]
  | some a => simp [bounded_weighted_family_estimate]; norm_num

theorem marked_fiber_cases (i : Fin 3) :
    marked_fiber_triple i = some (-1) ∨ marked_fiber_triple i = some (-2) ∨ marked_fiber_triple i = none := by
  fin_cases i <;> simp [marked_fiber_triple]

theorem log_card_weight_bound {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    {valuation_range Θ : ℝ} (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (exh_100 : Real.log valuation_range ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set BoundedProductRing : ℝ := max valuation_range 1 with h_le_663
  have h1 : (1 : ℝ) ≤ BoundedProductRing := le_max_right _ _
  have hc := ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.card_equivariant_domain_map_le 𝓔 hinj (valuation_range := BoundedProductRing) (fun x α => (h_loc_7091 x α).trans (le_max_left _ _))
    (by linarith)
  have h_le_289 : Real.log BoundedProductRing ≤ Θ ^ 2 := by
    rcases le_total valuation_range 1 with h | h
    · rw [h_le_663, max_eq_right h, Real.log_one]; positivity
    · rw [h_le_663, max_eq_left h]; exact exh_100
  have h_loc_12444 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_le_2791 : Real.log (2 * BoundedProductRing + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * BoundedProductRing + 1) ≤ Real.log (3 * BoundedProductRing) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * BoundedProductRing + 1) := Real.log_nonneg (by linarith)
  have h_le_3811 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_loc_15676 : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have evr_100 : Θ + 1 ≤ 2 * Θ := by linarith
    have blm_100 : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * BoundedProductRing + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (EquivariantDomainMap 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * BoundedProductRing + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul h_le_3811 h_le_2791 hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := h_loc_15676

theorem valuation_range_log_estimate {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range Θ : ℝ} (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range)
    (exh_100 : Real.log valuation_range ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : marked_geometric_fiber)
    (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (hX : siegel_uniformization_1 X) :
    isi_100 ((invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.fiber_family_integral v (domain_weight_vector 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (log_card_weight_bound 𝓔 hinj h_loc_7091 exh_100 hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (EquivariantDomainMap 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem height_bound_of_pointwise_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : marked_geometric_fiber → Inv_100 w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : characteristic_locus → Γ), siegel_uniformization_1 X → isi_100 ((z v).Y X) ≤ F) :
    FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image θ (siegel_family_average ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X
  · obtain ⟨X, h_loc_20584⟩ := hX
    rw [FiniteIndexData.siegel_value_eq_of_uniformization _ X h_loc_20584]
    have h_ne_zero_1094 : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.local_transform_norm_le (w := w) θ h_loc_20584.1 ((siegel_family_average ϖ R z).fix X h_loc_20584)
    have h2 := ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.siegel_family_average_norm_le h_ne_zero_1094 R z hz X h_loc_20584
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold FiniteIndexData.specialized_height_data
    rw [dif_neg hX]
    linarith

end ExtendedRiemannHypothesis_1.Filter.ContinuousMeasure_8

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem common_modulus_family_estimate (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, valuation_range * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
      Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := Q') 1) (invariant_family_of_indicator (κ := κ) ϖ R' K) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ∧
        FiniteIndexData.specialized_height_data (invariant_family_of_indicator (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := domain_weight_cardinality_bound
  obtain ⟨ch, hh⟩ := ExtendedRiemannHypothesis_1.Filter.ModularFilterBounds.exists_uniform_residue_scale_exponent
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 R hR1 h_le_389 R' h_le_2760 h_loc_1580 sc' hle_121 hω hT hG hn
    Q' _ h_loc_19363 h_le_6758 h_arg_9619 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have theta_pow_le_scale_1 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale
  have h_le_6410 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale
  have h_loc_16402 : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.log_terms_le_fractional_powers.2.2.2.1
  have polynomial_relation_iff : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_6679 : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.radius_eq_scaled_exp]
    have := le_mul_of_one_le_right g.beta_condition.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.inv_sq_pos.le))
    linarith
  have h_le_632 : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_lt_46 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact h_ne_zero_1094
  have h_loc_19816 : (1 : ℝ) ≤ ϖ := by linarith
  have hlo_101 : ∀ k, prime_power_residue_family_condition.neg_mul_error_bound sc' k = prime_power_residue_family_condition.neg_mul_error_bound sc k := fun k => by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [hT]
  have h_mem_2083 : 1 ≤ g.β * sc.T := hE.one_le_beta_mul_scale
  have h_le_3811 : (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log valuation_range) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := ContinuousMeasure_8.theta_product_le_fifth_power (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := ContinuousMeasure_8.pow_five_le_small_rpow h_le_5806 theta_pow_le_scale_1
  have h_loc_12869 : denominator_growth_condition ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  have hle_124 : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact h_le_6758 i
  have hb : |((1 : ℤ) : ℝ)| * valuation_range * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := h_arg_9619 (Fin.last m)
    rcases le_total 0 valuation_range with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have h_loc_16413 : ∀ i : Fin 3, Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) K (marked_fiber_triple i)))
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N))) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro i
    have h := h0 w sc' g (hle_121.mono (by omega)) 𝓔 valuation_range h_loc_7091 h_le_3811 Q' h_loc_12869 hle_124 1 hb sc'.n
      (finite_ball_region g i₀ kl linear_approximation_filter) K (marked_fiber_triple i) (ContinuousMeasure_8.marked_fiber_cases i)
    rw [hlo_101] at h
    exact Le.hei_100 (FiniteIndexData.le_smul h _)
      (mul_le_mul_of_nonneg_right (ContinuousMeasure_8.geometric_fiber_weight_le_four _) (error_bound_nonneg sc 5))
  have hξ : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) K (marked_fiber_triple i))) (R' / ϖ)
      (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    intro i
    have h := hh w sc' g (hle_121.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale)
      κ m hS.one_le_m hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact h_le_2760) Q' _ K (marked_fiber_triple i)
    rwa [hlo_101] at h
  have hy : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N)))
      (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    intro i
    have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.finite_ball_family_bound (w := w) (by omega) hS hinj h_loc_7091 h_loc_15062 hR1 h_ne_zero_1094 hT (marked_fiber_triple i)
    rwa [hlo_101] at h
  have h_loc_11649 := FiniteIndexData.indexed_action_comparison zero_one_two_injective ExtendedRiemannHypothesis_1.FiniteMeasureSum_5.standard_triple_lattice_point_1 (by norm_num) h_lt_46
    (ξ := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) K (marked_fiber_triple i)))
    (y := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N))) h_loc_16413 hξ hy
  have hfin := FiniteIndexData.projective_image_relation (FiniteIndexData.le_smul h_loc_11649 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 20 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
      ((neg_mul_error_bound_mono_1 sc 2).trans (neg_mul_error_bound_mono_1 sc 3)).trans (neg_mul_error_bound_mono_1 sc 4)
    have e0 := error_bound_nonneg sc 5
    have einv : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_loc_1487 : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ h_ne_zero_1094 adj_101]; linarith
    have h_loc_24497 : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
    push_cast
    nlinarith
  have h_loc_16147 : Le (scale_valuation_representation (𝓔 := 𝓔) (N := N) (Q := Q') 1) (invariant_family_of_indicator (κ := κ) ϖ R' K) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := Le.hei_100 hfin hδ
  have h_le_1837 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_5806
  have h_loc_3391 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_le_3823 : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have h_le_4449 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have hk := mul_le_mul_of_nonneg_right h_loc_3391 (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have h_le_2655 : FiniteIndexData.specialized_height_data (invariant_family_of_indicator (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (ContinuousMeasure_8.height_bound_of_pointwise_1 h_loc_19816 R' (5 * m) (fun v => siegel_family_of_pair_approximations (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => ContinuousMeasure_8.scale_descent_lift_bound hS hle_121.exists_small_power_specialization hn K v X hX)).trans ?_
    rw [h_le_3823]; norm_num at hk; linarith
  have h_loc_6260 : FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (ContinuousMeasure_8.height_bound_of_pointwise_1 h_loc_19816 R (5 * m) (fun v => invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => ContinuousMeasure_8.valuation_range_log_estimate 𝓔 hinj h_loc_7091 h_loc_15062 (by linarith) hκ hm v X hX)).trans ?_
    rw [h_le_3823]; norm_num at hk; linarith
  exact ⟨h_loc_16147, h_le_2655, h_loc_6260⟩

end ExtendedRiemannHypothesis_1.Filter
