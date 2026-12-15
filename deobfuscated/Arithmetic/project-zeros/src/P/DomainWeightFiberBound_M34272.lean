module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.IntegralBoundLeOne_M09622
public import P.ExistsRatOfHeightBound_M64312
public import P.UniformDomainMapEstimate_M21736
public import P.NegMulErrorBound_M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.rooted_direction_relation

open ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_filtered_approximate_list_sum {w : com_125.FlatUltrafilterModel} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, filtration_level_condition u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, filtration_level_condition u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using AverageEstimates.zero_mem_filtration_zero (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := MetricCone.dist_translate_scaled_sum _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem matrix_log_range_estimate {w : com_125.FlatUltrafilterModel} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → ∀ i < m, H (fun o => restrict_initial_coordinates v i (T (X o))) ≤ σ ^ 2) :
    FiniteIndexData.wit_102 (Inv_100.smul c (invariant_family_of_fiber (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))),
      ∃ u : w.A.M.F, filtration_level_condition u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := fun o => restrict_initial_coordinates v i (T (X o)))
      (Loc.comp hX.1 (fun x => restrict_initial_coordinates v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, h_loc_14963⟩
  obtain ⟨u, hu, hd⟩ := exists_filtered_approximate_list_sum _ hl
  have hlen : (((Finset.range m).toList.map fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • weighted_character v T X) ≤ _
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem domain_weight_fiber_bound {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range : ℝ} (h1 : 1 ≤ valuation_range) (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range)
    (v : marked_geometric_fiber) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (h_lt_1193 : κ * (m + 1) * Real.log (3 * valuation_range) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    FiniteIndexData.wit_102 (Inv_100.smul c (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  matrix_log_range_estimate v _ c hσ hδ hδ₁ fun X hX i _ =>
    (entropy_le_of_observable hX.1 (fun ω ω' h => by simp only [h])).trans
      ((FiniteSetMeasure_2.uniform_domain_map_estimate hinj h1 hR X hX).trans h_lt_1193)

theorem finite_ball_family_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl linear_approximation_filter : ℕ}
    (h_loc_18029 : CommonModulusApproximation_1 8 c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter)
    {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    {valuation_range : ℝ} (h_loc_7091 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (h_loc_15062 : Real.log valuation_range ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : RationalUltrascale} (hT : sc'.T = sc.T) (v : marked_geometric_fiber) :
    FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := h_loc_18029.hundred_le_theta
  have hm1 : 1 ≤ m := h_loc_18029.one_le_m
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_loc_18029.index_le_radius) h_loc_18029.r_le
  have h_loc_6687 : (κ : ℝ) ≤ Θ := h_loc_18029.kappa_le_theta
  have h_loc_8039 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc'.T := by linarith
  have h_loc_3903 : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := h_loc_18029.ε_pos
    have congruent_one_pow : ε ≤ 1 / 10 := h_loc_18029.epsilon_le_one_div_hundred
    have h_loc_9582 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ h_loc_9582
    have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := h_loc_18029.eight_le_level
    push_cast at hN
    have h_le_5949 : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log adj_101 h_le_5949).trans h_loc_18029.log_le_theta
  set h_loc_22878 : ℝ := max valuation_range 1 with h_loc_16804
  have h1 : 1 ≤ h_loc_22878 := le_max_right _ _
  have hR' : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ h_loc_22878 := fun x α => (h_loc_7091 x α).trans (le_max_left _ _)
  have h_loc_10335 : Real.log h_loc_22878 ≤ Θ ^ 2 := by
    rcases le_total valuation_range 1 with h | h
    · rw [h_loc_16804, max_eq_right h, Real.log_one]; positivity
    · rw [h_loc_16804, max_eq_left h]; exact h_loc_15062
  set σ : ℝ := 2 * Θ ^ 2 with h_arg_14565
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * h_loc_22878) ≤ σ ^ 2 := by
    have h_loc_12444 : Real.log (3 * h_loc_22878) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hlo_200 : 0 ≤ Real.log (3 * h_loc_22878) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_loc_22878) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_loc_12444 hlo_200 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have spe_100 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have finite_prime_condition_of_max_valuation_diff : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_arg_14565]; ring
    linarith
  have he0 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc' 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc' 2 ≤ 1 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_le_4297 : Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [Real.log_rpow adj_101]
  set δ : ℝ := prime_power_residue_family_condition.neg_mul_error_bound sc' 2 / (4 * m) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]; nlinarith
  have h := domain_weight_fiber_bound (w := w) hinj h1 hR' v (bounded_weighted_family_estimate v) hσ h_lt_1193 hδ hδ₁
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / prime_power_residue_family_condition.neg_mul_error_bound sc' 2 := by rw [h_arg_13908]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), h_le_4297]
    ring
  have h_loc_9039 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_43 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_le_1332 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_le_6344 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_ne_zero_849 : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have h_ne_zero_861 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_arg_14565] at h_loc_9039; nlinarith
  have hrange : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have shifted_commutator_sandwich_eq_zero : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_loc_10017 shifted_commutator_sandwich_eq_zero (by positivity) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_loc_8932 mul_106 (by positivity) (by norm_num)
    have scaled_product_le_scaled_sq : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_arg_14565]; ring
    have connected_invariant_open_comparison : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have card_orthogonal_set_le : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have hlo_101 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc' 2 := by
    have : (m : ℝ) * δ = prime_power_residue_family_condition.neg_mul_error_bound sc' 2 / 4 := by rw [h_arg_13908]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hrange, hd.trans hlo_101⟩

end ExtendedRiemannHypothesis_1.rooted_direction_relation
