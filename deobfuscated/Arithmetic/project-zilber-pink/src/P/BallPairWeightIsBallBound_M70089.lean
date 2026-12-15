module
public import P.ArithmeticMeasureData_M68006
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.OneLePolynomialSize_M04715
public import P.ScaledBallWeightBinary_M55108

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2.MeasureObstructions

open com_125

theorem not_mem_distinct_log_balls (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.inv_sq_pos.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_condition.le
  linarith

theorem ball_indicator_eq_ite (g : FiniteSetWithZeroAndFinset) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log j) (i : ℕ) :
    (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact not_mem_distinct_log_balls g h' hi hμ
    · exact not_mem_distinct_log_balls g h' hμ hi

theorem ball_pair_weight_of_mem (g : FiniteSetWithZeroAndFinset) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log j) :
    g.ball_pair_weight i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold FiniteSetWithZeroAndFinset.ball_pair_weight
  by_cases hm : m = 0
  · simp [hm, ball_indicator_eq_ite g hμ]
  · simp [hm]

theorem ball_pair_weight_is_ball_bound (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.is_ball_bound (g.ball_pair_weight i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [ball_pair_weight_of_mem g i₀ i₁ m hμ, ball_pair_weight_of_mem g i₀ i₁ m hμ']
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem zero_family_ball_bounds (g : FiniteSetWithZeroAndFinset) (n : ℕ) :
    nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) ∧ g.is_ball_bound (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2.MeasureObstructions

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem finite_system_unit_bound (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y),
      pair_scale_construction x y I.hxy X (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) σ lo integer_index_set ∧ integer_index_set.NumberFieldApproximationData lo' hi' := by
  classical
  have hx : ∀ m μ, FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) m μ = scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ := by
    intro m μ
    simp only [FlatUltrafilterModel.galois_reindex_weights]
    rw [if_pos trivial, ← I.pos_base_eq, I.indicator_injective_1.extend_apply]
  have hy : ∀ τ m μ, FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [FlatUltrafilterModel.galois_reindex_weights]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.not_mem_range_pos ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [FlatUltrafilterModel.galois_reindex_weights]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ = 0 := by
    intro m μ hm
    simp [scaled_ball_weight, FiniteSetWithZeroAndFinset.ball_pair_weight, show m ≠ 0 by omega]
  have pol_110 : 1 ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have h_le_8034 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ pol_110
  have hme_102 : sc.T ^ c ≤ g.β := K.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ h_le_8034).trans hme_102
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * measure_eq_2 := le_mul_of_one_le_right (by linarith) pol_110
    have h2 : 1 ≤ g.β * measure_eq_2 := h_le_1699.trans h1
    have h3 : g.β * measure_eq_2 ≤ (g.β * measure_eq_2) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.scaled_beta_cube_le_gamma]
  have hQ : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have h_loc_14421 : lo ≤ g.β * sc.T ^ 2 := by
    have h_le_8576 : measure_eq_2 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ pol_110 (by norm_num)
    have h2 : measure_eq_2 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_le_8576 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * measure_eq_2 ^ 2 := I.exp_factor_le_scale_sq
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.SmallRangeSequence (fun α => Alg_100 (pos α)) := K.small_range_sequence_of_bounds fun α => K.finite_scale_of_differential_data (I.family_differential_data α)
  have h_loc_8795 : ∀ α, nonnegative_function_family_bound sc.n (scaled_ball_weight g (K.iA α) (padic_place_weight p)) ∧ g.is_ball_bound (scaled_ball_weight g (K.iA α) (padic_place_weight p)) ∧
      ∀ m μ, scaled_ball_weight g (K.iA α) (padic_place_weight p) m μ ≤ 1 := by
    intro α
    have J := K.U.coordinate_polynomial_sum α (Alg_100 (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, MeasureObstructions.ball_pair_weight_is_ball_bound g (K.log_place_bound α), J.le_one⟩
    have hs := J.concatenate_intervals
    rw [K.scale_parameters_eq.2.1] at hs
    exact hs
  have com_102 : ∀ γ τ, FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (γ, τ) = 0 ∨
      ∃ α, FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (γ, τ) = scaled_ball_weight g (K.iA α) (padic_place_weight p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [FlatUltrafilterModel.galois_reindex_weights]
        rw [if_pos hτ, I.indicator_injective_1.extend_apply]
      · refine Or.inl ?_
        simp only [FlatUltrafilterModel.galois_reindex_weights]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have h_loc_10103 : K.galois_profile_condition Alg_100 (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases com_102 γ τ with h | ⟨α, h⟩
    · rw [h]
      exact MeasureObstructions.zero_family_ball_bounds g sc.n
    · rw [h]
      exact h_loc_8795 α
  have hint : ∀ m μ, FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, σ) m μ ≤ FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) m μ ∧
      FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) (m + 1) μ ≤ FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have weight_difference_bound : ∀ m μ, (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) m μ : ℝ) - FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) m μ : ℝ) -
        FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, σ) m μ) ∧
      lo * ((FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, σ) m μ : ℝ) - FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases GlobalMeasure_4.scaled_ball_weight_binary g (K.iA α₀) (padic_place_weight p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.support_subset_interval m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ h_le_8034)
      linarith [I.lower_scale_ge]
  have heq : ∀ τ', τ' ≠ σ → FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (x, τ') = FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨integer_index_set, h_loc_22387⟩ := NumberFieldDistribution_2.exists_coordinate_family K hc hc₂ h_loc_10103 hν I.eventually_norm_sub_fderiv_le_second_variable I.hxy hQ σ I.lower_scale_ge h_loc_14421 hint weight_difference_bound heq
  refine ⟨integer_index_set, h_loc_22387, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_loc_22387
  rw [ha, ha] at h
  have e1 : split_two_indices x y I.hxy none = x := rfl
  have e2 : split_two_indices x y I.hxy (some (.inr integer_index_set.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.support_subset_interval m μ h

theorem lower_le_upper_1 (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : polynomial_size_2 p ≠ 1 := fun h => I.hσ ((prime_index_eq_one_iff p K.frob).1 h)
  have hf2 : 2 ≤ polynomial_size_2 p := by
    have := GaloisFields.one_le_polynomial_size p
    omega
  have hP2 : (2 : ℝ) ≤ place_index p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (place_index p : ℝ) ≤ padic_place_weight p := by
    unfold padic_place_weight
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := log_sub_le_weight_integral g (K.iA α₀) (show 1 ≤ padic_place_weight p by linarith)
  have hpos : 0 < weight_family_integral 1 (scaled_ball_weight g (K.iA α₀) (padic_place_weight p)) := by
    have hl : Real.log 2 ≤ Real.log (padic_place_weight p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.scale_eq_4
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have h_loc_19828 : weight_family_integral 1 (scaled_ball_weight g (K.iA α₀) (padic_place_weight p)) = 0 := by simp [weight_family_integral, h0]
    linarith
  exact (I.support_subset_interval 0 μ hμ).1.trans (I.support_subset_interval 0 μ hμ).2

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasures_2
