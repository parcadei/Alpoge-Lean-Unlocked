module
public import P.WeightedPlaceVector_M58418
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M17243
public import P.ExistsUniformAuxiliaryThreshold_M63088
public import P.ScaleSeparationEstimates_M45132

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.QuantitativeMeasureBounds
open com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_interval_comparison_transfer {g : FiniteSetWithZeroAndFinset} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : galois_interval_comparison (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : galois_interval_comparison (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := h5 i
  refine ⟨e1, e2, spe_100, fun eva_108 => ?_⟩
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := finite_prime_condition_of_max_valuation_diff eva_108
  have hlt : ball_scale g i < ball_scale g (i + 1) := by
    unfold ball_scale
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (exists_square_decomposition_of_quartic.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem place_coordinate_apply {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    place_coordinate_index (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [place_coordinate_index]

theorem place_coordinate_index_injective {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : place_coordinate_index (n := n) p j α = place_coordinate_index p j' α') :
    j = j' ∧ α = α' := by
  unfold place_coordinate_index at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end com_125.Field.Quantitative_1.subspace_bound_condition.QuantitativeMeasureBounds

namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_galois_scale_exponents (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p (fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p (fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * ball_scale g (iA α) / (place_index p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨h_arg_14798, -, h_loc_3218⟩ := exists_prime_le_of_derivative_det_not_mem hH
  refine ⟨max 10 h_arg_14798, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h_le_1428 : h_arg_14798 ≤ c₂ := (le_max_right _ _).trans hc₂
  have h_le_5754 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := exists_rank_one_scale_threshold (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := exists_rank_one_scale_threshold_1 (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := exists_uniform_rank_one_threshold (L := L) c₂ cF
  obtain ⟨h_loc_8047, h₅⟩ := exists_uniform_rank_one_constants (L := L) c₂ cF h_le_5754
  obtain ⟨c₆, h₆⟩ := rank_one_family_bound (L := L) c₂ cF h_le_5754
  refine ⟨max (max c₁ c₃) (max c₄ (max h_loc_8047 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.h_arg_7989
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_loc_11719 : h_loc_8047 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have h_loc_21644 : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c h_loc_11719 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  have h_loc_6445 := h₆ c h_loc_21644 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  have h_loc_10103 := U.paired_bounds p hp
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).hundred_le_parameter
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have h_le_2949 : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).log_terms_le_fractional_powers.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ pol_110 (by omega)).trans h3
  have h_lt_1188 : 0 < g.β := lt_of_lt_of_le (by positivity) h_le_2949
  have h_lt_154 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr h_loc_18580) (U.ctx p hp).eta
  let coordinate_components_invariant_1 : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → local_coordinate_family κ Ps sc.n) → ℝ := fun pos =>
    (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) (valuation_extension_point w p U.lv.normalization_eq pos st)
  let submodule_dimension_bound_of_span : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * ball_scale g (iA α) / (place_index p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have exists_square_parameter_configuration : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → local_coordinate_family κ Ps sc.n), Function.Injective pos →
      pos α₀ = place_coordinate_index coordinate_components_invariant_1 j α₀ → place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀)) + submodule_dimension_bound_of_span α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have h_le_3288 : 4 ≤ place_index p := by
      have h_lt_382 := (hyp.finite_place_sum_bound p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((is_term_binary_apply α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) h_lt_154.le)
      have h4 : (4 : ℝ) ≤ (place_index p : ℝ) := by simp only [place_index]; linarith
      exact_mod_cast h4
    have h_mem_533 := (h₄ c hc₄ w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have h_le_6593 : 0 ≤ 5 * ball_scale g (iA α₀) / (place_index p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_lt_1188.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, h_loc_24735, hhi⟩ : ∃ hi : ℝ, galois_interval_comparison (g := finite_ball_data_1 g sc.T) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)
        (place_coordinate_index coordinate_components_invariant_1 j α₀) (place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * ball_scale g (iA α₀) / (place_index p : ℝ) := by
      rcases Nat.eq_zero_or_pos (ball_index_bound g (iA α₀) (place_index p)) with h0 | h0
      · refine ⟨0, QuantitativeMeasureBounds.galois_interval_comparison_transfer h_mem_533 h_lt_1188 h_lt_154 ?_ 0, h_le_6593⟩
        rw [h0]
        simp [ball_scale]
      · exact ⟨_, h_mem_533, (ball_index_scale_le g (iA α₀) (place_index p) h_le_3288).2 h0⟩
    have h_loc_23479 : (U.ctx p hp).RelativeDifferentialPointData (ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀)) := by
      rw [QuantitativeMeasureBounds.place_coordinate_apply]
      exact h₁ c hc₁ w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index coordinate_components_invariant_1 j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have exh_100 := (h_loc_10103.2 (place_coordinate_index coordinate_components_invariant_1 j α₀)).2.2
    have hxy : place_coordinate_index coordinate_components_invariant_1 j α₀ ≠ place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀ := fun h =>
      absurd (QuantitativeMeasureBounds.place_coordinate_index_injective (n := sc.n) coordinate_components_invariant_1 (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (finite_ball_data_1 g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg h_lt_1188.le h_loc_18580.le)
    have hd := h_loc_3218 c₂ h_le_1428 cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ (U.ctx p hp) (local_coordinate_family κ Ps sc.n)
      (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl h_loc_10103
      hcard U.lv.normalization_eq (siegel_uniformization_1.exists_level_three_translate (E := fun o γ => U.lv.normalization_eq γ o) (E' := fun o α => V α o) U.lv.local_measure_condition_8) h_loc_6445
      (place_coordinate_index coordinate_components_invariant_1 j α₀) (place_coordinate_index coordinate_components_invariant_1 (j + 1) α₀) g.β hi (5 * ball_scale g (iA α₀) / (place_index p : ℝ)) hxy hσ h_le_2949
      h_loc_24735 le_rfl hhi h_le_6593 h_loc_23479 hsucc exh_100 pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have h_loc_5392 : (finite_ball_data_1 g sc.T).β = g.β := rfl
    rw [h_loc_5392, hz] at hd
    simp only [F, submodule_dimension_bound_of_span]
    linarith
  let h_loc_9315 : ℕ → Finset κ → κ → local_coordinate_family κ Ps sc.n := fun j M α =>
    if α ∈ M then place_coordinate_index coordinate_components_invariant_1 (j + 1) α else place_coordinate_index coordinate_components_invariant_1 j α
  have h_inj_152 : ∀ j M, j < sc.n → Function.Injective (h_loc_9315 j M) := by
    intro j M hj α α' h
    simp only [h_loc_9315] at h
    split_ifs at h <;> exact (QuantitativeMeasureBounds.place_coordinate_index_injective (n := sc.n) coordinate_components_invariant_1 (by omega) (by omega) h).2
  have h_loc_13319 : ∀ j < sc.n, ∀ M : Finset κ, F (h_loc_9315 j ∅) ≤ F (h_loc_9315 j M) + ∑ α ∈ M, submodule_dimension_bound_of_span α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have h_loc_12675 : Function.update (h_loc_9315 j M) a (place_coordinate_index coordinate_components_invariant_1 (j + 1) a) = h_loc_9315 j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [h_loc_9315]
      · simp [h_loc_9315, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : h_loc_9315 j M a = place_coordinate_index coordinate_components_invariant_1 j a := by simp [h_loc_9315, ha]
    have hy : place_coordinate_index coordinate_components_invariant_1 (j + 1) a ∉ Set.range (h_loc_9315 j M) := by
      rintro ⟨α, hα⟩
      simp only [h_loc_9315] at hα
      split_ifs at hα with h_loc_21744
      · obtain ⟨-, rfl⟩ := QuantitativeMeasureBounds.place_coordinate_index_injective (n := sc.n) coordinate_components_invariant_1 (by omega) (by omega) hα
        exact ha h_loc_21744
      · exact absurd (QuantitativeMeasureBounds.place_coordinate_index_injective (n := sc.n) coordinate_components_invariant_1 (by omega) (by omega) hα).1 (by omega)
    have h1 := exists_square_parameter_configuration j hj a (h_loc_9315 j M) (h_inj_152 j M hj) hpa hy
    rw [h_loc_12675] at h1
    rw [Finset.sum_insert ha]
    linarith
  have h_le_5716 : ∀ j ≤ sc.n, F (h_loc_9315 0 ∅) ≤ F (h_loc_9315 j ∅) + (j : ℝ) * ∑ α, submodule_dimension_bound_of_span α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h_loc_13319 j (by omega) Finset.univ
      have h3 : h_loc_9315 j Finset.univ = h_loc_9315 (j + 1) ∅ := by
        funext α
        simp [h_loc_9315]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, submodule_dimension_bound_of_span α = (j : ℝ) * ∑ α, submodule_dimension_bound_of_span α + ∑ α, submodule_dimension_bound_of_span α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := h_le_5716 sc.n le_rfl
  have h0 : h_loc_9315 0 ∅ = fun α => place_coordinate_index coordinate_components_invariant_1 0 α := by
    funext α
    simp [h_loc_9315]
  have hn : h_loc_9315 sc.n ∅ = fun α => place_coordinate_index coordinate_components_invariant_1 sc.n α := by
    funext α
    simp [h_loc_9315]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end com_125.Field.Quantitative_1.subspace_bound_condition
