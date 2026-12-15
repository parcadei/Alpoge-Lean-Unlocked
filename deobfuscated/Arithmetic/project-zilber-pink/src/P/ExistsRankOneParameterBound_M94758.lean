module
public import P.UltrafilterGaloisBounds_M67883
public import P.NumberFieldCoordinateConditions_M21008
public import P.FoldEqFilterOfZero_M82388
public import P.ConjugateCoordinateFamilyNonnegative_M84367
public import P.MulLogLePowOfLe_M53710
public import P.SecondaryScaleErrorBound_M17503

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def admissible_coordinate {κ : Type} {Ps : Finset (PadicComplexValuation L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : local_coordinate_family κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem exists_rank_one_parameter_bound (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ sc₂ : RationalUltrascale, ultrascale_ball_condition_1 w sc sc₂ g c₂ cF → ∀ sc₁ : RationalUltrascale,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (scaled_pair_sum : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], nonnegative_function_family_bound sc.n a →
        (finite_ball_data_1 g sc.T).is_ball_bound a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.InvariantPairApproximation sc₁ scaled_pair_sum N a, ∀ X', siegel_uniformization_1 X' → w.WeightedFiberEstimate (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : local_coordinate_family κ Ps sc.n, NeZero (ball_index_weight (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.Inv_100 sc₂ (local_coordinate_family κ Ps sc.n) (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : characteristic_locus → mem_of_coordinate_extension w.D (q α)), Λ.part (Sum.inl α) X' = w.coordinate_measure (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr x))), siegel_uniformization_1 X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = prime_power_fiber_scaling_finset_sum Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (mem_polar_cone_1 (y τ') ∧ w.WeightedFiberEstimate (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := LocalVolumeBounds.exists_height_scale_threshold (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee h_le_5658 hG₂
    exh_100 h_loc_14253 eva_108 => ?_⟩
  haveI := eva_108
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).measure_eq_1
  obtain ⟨height_bound_scaled_monomial, h_le_8100, hcard, h_loc_24193⟩ := hc₀ c hc w sc g σ κ iA is_term_binary_apply S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, h_loc_1239, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, h_loc_10975⟩ := hI
  obtain ⟨hω₁, hn₁, h_loc_492, h_loc_480⟩ := h₁
  have hW₂ : w.finite_ball_scale_bound c₂ sc₂ (finite_ball_data_1 g sc.T) sc₂.T := h_loc_10975.2
  have hω : w.GeneratedFunctionAlgebra sc₂.ω := hW₂.2.1.generated_algebra_of_ideal_bounds
  have hW : w.finite_ball_scale_bound c sc g sc.T := h.log_terms_le_fractional_powers.2
  have extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T := hW.2.2
  let reindex_coefficients : Finset (local_coordinate_family κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => admissible_coordinate σ sc.n i.1
  have ha0 : ∀ i ∉ reindex_coefficients, conjugate_weight_family g σ sc.n iA is_term_binary_apply S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ admissible_coordinate σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [conjugate_weight_family, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact GaloisMeasureFamily.conjugate_weight_of_multiplicity_le σ iA is_term_binary_apply S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power]) (by norm_num)
  have h_loc_1392 : ∀ α τ', ∃ J' : w.InvariantPairApproximation sc₁ τ' (q α) ((conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals),
      J'.Y = (J α τ').Y := fun α τ' =>
    FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α τ') hω₁ hn₁ h_loc_492 h_loc_480 hT hee h_le_5658 (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, h_loc_480, hn₁]; exact height_bound_scaled_monomial α)
  have h_loc_12550 : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.InvariantPairApproximation sc₁ τ' (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S (Sum.inr x, τ')),
        ∀ X', siegel_uniformization_1 X' → w.WeightedFiberEstimate (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    h_loc_14253 τ' _ _ (GaloisMeasureFamily.conjugate_coordinate_family_nonnegative σ iA is_term_binary_apply S h.depth sc.one_le_parameter x τ')
      (GaloisMeasureFamily.ball_bound_conjugate_weight σ iA is_term_binary_apply S sc.T x τ') (GaloisMeasureFamily.conjugate_weight_apply σ iA is_term_binary_apply S x τ')
      (h_le_8100 x).1 (h_le_8100 x).2
  let hlo_141 : ∀ (γ : local_coordinate_family κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.InvariantPairApproximation sc₁ τ' (ball_index_weight (Ps := Ps) g sc.T sc.n q γ) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.InvariantPairApproximation sc₁ τ' (ball_index_weight (Ps := Ps) g sc.T sc.n q γ) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S (γ, τ')))
      (fun α => (h_loc_1392 α τ').choose) (fun x => (h_loc_12550 x τ').choose) γ
  let lift_period_matrix : ∀ i : reindex_coefficients, w.InvariantPairApproximation sc₁ i.1.2 (ball_index_weight (Ps := Ps) g sc.T sc.n q i.1.1) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S i.1) :=
    fun i => hlo_141 i.1.1 i.1.2
  have h_loc_9472 : (reindex_coefficients.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : reindex_coefficients.card ≤ Fintype.card (local_coordinate_family κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (reindex_coefficients.card : ℝ) ≤ (Fintype.card (local_coordinate_family κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, h_le_1058, ho, hc⟩ := FinitePlaceMeasure_2.secondary_scale_error_bound sc.hundred_le_thirtieth_power hT₂ he₁ he₂ sc₂.linear_count_le_log_cube h_loc_9472
    h_loc_24193 extension_size_le (by linarith [sc₁.cubic_splitting_bound, sc₁.hundred_le_thirtieth_power]) hG₂
  have hst : ∀ i : local_coordinate_family κ Ps sc.n × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound sc₂.n (conjugate_weight_family g σ sc.n iA is_term_binary_apply S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').concatenate_intervals
    · rw [hn₂]; exact GaloisMeasureFamily.conjugate_coordinate_family_nonnegative σ iA is_term_binary_apply S h.depth sc.one_le_parameter x τ'
  obtain ⟨Λ, shear_error_le_max, house_zero_2⟩ := FlatUltrafilterModel.Inv_100.reindex_supported_approximation w (sc := sc₂) (sc' := sc₁) reindex_coefficients ha0 lift_period_matrix hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (h_loc_480.trans h_loc_1239.symm) hT₁.ge hst hε he exh_100 hN hG h_le_1058
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => house_zero_2 _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (shear_error_le_max (Sum.inl α) X').trans ?_
    unfold FlatUltrafilterModel.invariant_pair_sum FlatUltrafilterModel.coordinate_measure
    refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ reindex_coefficients from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (h_loc_1392 α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.invariant_pair_sum reindex_coefficients lift_period_matrix (Sum.inr x) X' from shear_error_le_max _ X']
    unfold FlatUltrafilterModel.invariant_pair_sum
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ reindex_coefficients
    · right
      simp only [dif_pos hm]
      exact ⟨(lift_period_matrix ⟨_, hm⟩).preserved_under_nonneg_shift X' hX', (h_loc_12550 x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
