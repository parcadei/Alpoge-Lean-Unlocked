module
public import P.RelativeDifferentialPointData_M26888
public import P.GaloisFieldMeasureCondition_M09036
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.FieldMeasureOfBallScale_M89979
public import P.ApproximateRatioBound_M65355
public import P.NotMemTwoCenteredIntervals_M19109

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

theorem nonnegative_family_of_degree_le {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (h : n ≤ n') : nonnegative_function_family_bound n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem sum_ball_indicators (g : FiniteSetWithZeroAndFinset) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    ∑ j ∈ s, (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.scale_intervals_disjoint hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.scale_intervals_disjoint (by rintro rfl; exact hi hj)) h' hμ) _

theorem ball_pair_weight_bounded (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.is_ball_bound (g.ball_pair_weight i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · rw [sum_ball_indicators g _ hμ, sum_ball_indicators g _ hμ']
    · rfl
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem mul_inv_pow_le_of_log_le {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have exists_spanning_coordinates : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h exists_spanning_coordinates.le)

theorem self_and_square_le {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5

namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_galois_ball_threshold_2 (hH : galois_field_measure_condition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_arg_11237 : ℕ, c₂ ≤ h_arg_11237 ∧ ∀ cF : ℕ, h_arg_11237 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ sc₂ : RationalUltrascale, ultrascale_ball_condition_1 w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : UltrascaleBallData w c₂ cF sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = discretization_index (place_index p) (ball_scale_1 g sc.T) ∧
          K.galois_profile_condition (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) := by
  obtain ⟨cH, h_mem_1800, blo_104⟩ := field_measure_of_ball_scale hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := blo_104 cF hcF
  obtain ⟨c₃, hc₃⟩ := NumberFieldMeasure_5.rank_one_family_scale_bound (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨h_loc_14336, h_loc_17953, h_arg_6609, h_loc_18984⟩, h_loc_24037, h_arg_2089, h_loc_7839, h_arg_548, h_le_5345, h_arg_6290, h_arg_3046, h_cont_47⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.log_terms_le_fractional_powers h.eta hI
  have h_le_8100 := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA is_term_binary_apply S q X V Ps s h fun α => (J α 1).measure_eq_1
  obtain ⟨⟨h_arg_2012, h2n, h_le_4890, h_lt_248, h_loc_20011⟩, h_loc_809, ⟨h_lt_665, h_arg_8312, h_arg_13190⟩, h_le_1022, h_arg_5124, h_loc_2028⟩ := hI
  obtain ⟨h_loc_15541, h_arg_7873, h_loc_13041, -⟩ := h.finite_place_sum_bound p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_10696 : sc.T ≤ sc₂.T := by rw [h_loc_20011]; exact le_self_pow₀ pol_110 (by norm_num)
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ sc₂.T := le_trans pol_110 h_loc_10696
  have h_loc_7220 : (100 : ℝ) ≤ sc₂.T := le_trans hT h_loc_10696
  have h_loc_12435 : Real.exp (g.K * g.η) ≤ sc.T := h.log_terms_le_fractional_powers.2.1.2.1
  have h_le_8613 : sc.T ^ c ≤ g.β := h.log_terms_le_fractional_powers.2.1.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_8613
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ sc.T := h.log_terms_le_fractional_powers.2.2.2
  obtain ⟨h_lt_1085, h_loc_1976⟩ := NumberFieldMeasure_5.self_and_square_le pol_110 h_le_7833
  have hP2 : 2 ≤ place_index p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have h_loc_20489 : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D := by rw [h_loc_20489]; exact Module.finrank_pos
  have h_le_7061 : (place_index p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) h_loc_13041
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_loc_17252 : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans h_loc_17252 (le_trans ?_ h_loc_13041)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have h_loc_22745 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← h_loc_20489]; exact h_loc_24193
  have h_le_4833 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := padic_place_weight p with hQ
  have h_loc_3705 : 1 ≤ Q := one_le_pow₀ hP1
  have h_loc_21966 : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) h_loc_13041
    have := (abs_norm_eq_pow_and_degree_bounds p).2.2
    rw [← h_loc_20489] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, finite_ball_cutoff (finite_ball_data_1 g sc.T) (iA α) Q ≤ (finite_ball_data_1 g sc.T).K := by
    intro α
    have h_loc_21171 : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) h_loc_21966) g.inv_sq_pos.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have h_loc_13532 : ∀ α, nonnegative_function_family_bound sc.n (scaled_ball_weight (finite_ball_data_1 g sc.T) (iA α) Q) := fun α =>
    NumberFieldMeasure_5.nonnegative_family_of_degree_le (log_sub_le_weight_integral (finite_ball_data_1 g sc.T) (iA α) h_loc_3705).2.1 sc.one_le_parameter
  have h_loc_16397 : ∀ α, (finite_ball_data_1 g sc.T).is_ball_bound (scaled_ball_weight (finite_ball_data_1 g sc.T) (iA α) Q) := fun α =>
    NumberFieldMeasure_5.ball_pair_weight_bounded _ (htop α)
  have h_le_3549 : ∀ α, ∀ m μ, scaled_ball_weight (finite_ball_data_1 g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (log_sub_le_weight_integral (finite_ball_data_1 g sc.T) (iA α) h_loc_3705).2.2.1
  have h_loc_10362 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_le_1699 mem_base_of_mem_dvr_localizations
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [h_loc_18984, h_loc_17953, h_loc_24037, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_mem_1528 | h_mem_1528
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_10362 (by omega)) h_mem_1528) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h_mem_1528.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.UltrascaleGrowthEstimates sc₁ σ κ (fun α => scaled_ball_weight (finite_ball_data_1 g sc.T) (iA α) Q) g.β cF :=
    { coordinate_polynomial_sum := fun α N _ hN exh_100 => Classical.choose
        (h_cont_47 σ (scaled_ball_weight (finite_ball_data_1 g sc.T) (iA α) Q) N (h_loc_13532 α) (h_loc_16397 α) (h_le_3549 α) (hadm N hN)
          (by rw [← h_loc_24037]; exact exh_100)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [h_loc_809, one_div]
    exact inv_anti₀ (by norm_num) (le_trans h_loc_7220 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by omega)))
  have h_loc_9398 : 0 ≤ sc₂.e := sc₂.ramification_index_pos.le
  have h_loc_8506 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [h_loc_7839, h_loc_809]
    refine NumberFieldMeasure_5.mul_inv_pow_le_of_log_le mem_base_of_mem_dvr_localizations ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have h_loc_21707 : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_7220 2)
          exact mul_le_mul h_loc_21707 (le_trans h_le_4833 h_loc_10696) h_loc_8506 (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have h_le_4787 : 0 ≤ sc₁.e := sc₁.ramification_index_pos.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg h_loc_8506 h_le_4787
    linarith
  have hG : (50 * w.extension_set_of_finset * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have hne_106 : 0 ≤ sc₁.G := by linarith [sc₁.cubic_splitting_bound, sc₁.hundred_le_thirtieth_power]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hne_106) h_arg_6290
    have hc : 2500 * w.extension_set_of_finset ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.extension_set_of_finset ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have polynomial_relation_iff : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.extension_set_of_finset ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul polynomial_relation_iff h_loc_1976 (sq_nonneg _) (pow_nonneg adj_101.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ h_loc_8506 h_le_4833 4
            exact mul_le_mul e1 e2 (pow_nonneg h_loc_8506 4) (mul_nonneg (pow_nonneg adj_101.le 2) adj_101.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ pol_110 (by norm_num)
        _ = sc₂.T := h_loc_20011.symm
    calc (50 * w.extension_set_of_finset * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.extension_set_of_finset ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [h_loc_7839, h_loc_24037, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have hne_106 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have exc_101 : (0 : ℝ) ≤ sc₂.T := by linarith
            have h_loc_21473 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [h_loc_20011]; exact pow_le_pow_right₀ pol_110 (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul h_loc_21473 (pow_le_pow_left₀ hne_106 (le_trans h_loc_22745 h_loc_10696) 2) (pow_nonneg hne_106 2) exc_101
            exact mul_le_mul e1 le_rfl (pow_nonneg exc_101 2) (mul_nonneg exc_101 (pow_nonneg exc_101 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := NumberFieldMeasure_5.mul_inv_pow_le_of_log_le mem_base_of_mem_dvr_localizations this
  have hlo_168 : U.Num_100 sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine FlatUltrafilterModel.UltrascaleGrowthEstimates.lie_word_functional_of_index_bounds w U (FlatUltrafilterModel.parameter_size_condition.generated_algebra_of_ideal_bounds (w := w) h_loc_2028.2.2.1) ?_ (h_loc_14336.trans h_arg_2012.symm)
      (h_loc_17953.trans h2n.symm) h_arg_2089 (h_loc_18984.trans h_lt_248.symm) (le_of_eq h_loc_24037.symm) ?_ hε he h_arg_3046 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ mem_base_of_mem_dvr_localizations)) ho
    · rw [h_loc_24037]; exact le_trans h_lt_1085 h_loc_10696
    · intro α; rw [h2n]; exact h_loc_13532 α
    · exact le_trans (le_trans h_le_4833 h_loc_10696) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < ball_scale_1 g sc.T := by
    unfold ball_scale_1
    have h_loc_18083 := mul_le_mul h_le_1699 hT (by norm_num) g.beta_condition.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨h_arg_13941, h_arg_7472, -⟩ := discretization_index_spec hP2 hx1
  have h_le_4358 : (place_index p : ℝ) ≤ g.β * sc.T := le_trans h_le_7061 (le_mul_of_one_le_left adj_101.le h_le_1699)
  have h_le_938 : c₂ ≤ cF := by omega
  have h_le_8739 : sc.T⁻¹ ≤ (finite_ball_data_1 g sc.T).η := h.eta
  have h_loc_25213 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, h_lt_248]; exact sc.log_bound_eq
  have h_le_281 : ∀ α, (finite_ball_data_1 g sc.T).β * Real.exp (iA α * (finite_ball_data_1 g sc.T).η) ≤
      (finite_ball_data_1 g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.inv_sq_pos.le)) h_loc_12435) g.beta_condition.le
  have hne_108 : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨h_loc_14336.trans h_arg_2012.symm, h_loc_17953.trans h2n.symm, h_loc_18984.trans h_lt_248.symm, h_loc_24037, h_arg_2089⟩
  refine ⟨⟨h_loc_2028, h_le_938, h_loc_20011, hT, h_le_8739, h_le_7833, h_loc_15541, h_arg_7873, h_loc_13041, h_le_4833, h_loc_25213, iA, htop, h_le_281, sc₁, hne_108,
    U, hlo_168, discretization_index (place_index p) (ball_scale_1 g sc.T), ⟨_, rfl⟩, h_arg_13941, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans h_arg_7472.le ?_
    show (place_index p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right h_le_4358 (pow_nonneg (mul_nonneg g.beta_condition.le adj_101.le) 3)
  · intro i
    have := NumberFieldMeasure_5.geometric_transform_coordinate_bound g sc.T σ sc.n sc.one_le_parameter κ Ps iA is_term_binary_apply S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, exh_100⟩ := h_le_8100 γ
    refine ⟨h0, ?_, exh_100⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [h_loc_18984, h_loc_17953, h_loc_24037, h_loc_20011]
    exact hY

end com_125.Field.Quantitative_1.subspace_bound_condition
