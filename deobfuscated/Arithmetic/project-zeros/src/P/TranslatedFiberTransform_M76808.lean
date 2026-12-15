module

public import P.Eval2PderivSumSmulMap_M00513
public import P.SeparatedScaleBounds_M23067
import P.ExistsRatOfHeightBound_M64312
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.EntropyLeLogCardOfLoc_M03106
import P.EntropyLeOfObservable_M67268
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsMaximalIdealOfValuation_M89781
import P.DiscreteScaleBounds_M85479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PeriodResidues

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

private theorem list_parameter_bound {S ε RationalSymplecticTransport AnalyticParametrization δ K : ℝ} (ω : indexed_polynomial_family_parameter_condition) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (h_lt_515 : 0 ≤ RationalSymplecticTransport) (h_le_4388 : 0 ≤ AnalyticParametrization) (hK0 : 0 ≤ K) (hRs : RationalSymplecticTransport ≤ S)
    (hBs : AnalyticParametrization ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s RationalSymplecticTransport AnalyticParametrization ∧ dist s x ≤ δ)
    (h_loc_16046 : (l.length : ℝ) * (RationalSymplecticTransport + ε) ≤ S) (hle_127 : (l.length : ℝ) * (AnalyticParametrization + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (RationalSymplecticTransport + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (RationalSymplecticTransport + ε)) (l.length * (AnalyticParametrization + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h_loc_16046 hle_127 hK ⊢
    have exc_101 : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := hl x (by simp)
    have h_le_1872 : 10 ^ 4 * ((t.length : ℝ) * (RationalSymplecticTransport + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) h_le_1872
    obtain ⟨u, hu, hd, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (RationalSymplecticTransport + (t.length : ℝ) * (RationalSymplecticTransport + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := MetricCone.dist_translate_scaled_sum s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem translated_fiber_transform {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : marked_geometric_fiber) :
    padic_coefficient_condition fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => residue_translate a.2 (fiber_weight_transform v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // residue_translate a.2 (fiber_weight_transform v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((fiber_weight_transform v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [residue_translate]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [residue_translate] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem separated_scale_siegel_estimate {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : Inv_100 w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : cartier_image_condition Y R D o) :
    cartier_image_condition (invariant_siegel_product (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.WeightedFiberEstimate (siegel_family_statistic v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have h_loc_17477 := hr.log_identity
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hδ1 := hr.inv_le_one_1
  have h_lt_505 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_20382 : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_le_5975 : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_loc_17477
  have h_le_1318 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have h_le_6323 : S ≤ S ^ 2 := by nlinarith
  have root_relations : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have h_le_930 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have h_le_3081 : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right h_le_930 (pow_nonneg h_loc_20382 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have coefficient_norm_4 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_lt_325 : 0 ≤ Real.log S := by linarith
  have h_loc_3728 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_6374 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ prime_bound_le]
    have : 1 ≤ S₁ * δ := by
      have h_le_5167 := hr.inv_scale_le
      rw [div_le_iff₀ (by linarith)] at h_le_5167
      linarith
    have h2 := mul_le_mul_of_nonneg_left this h_loc_20382
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have h_le_1556 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  set RationalSymplecticTransport := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set AnalyticParametrization := 2000 * (σ + 1) with hBs
  have h_lt_515 : 0 ≤ RationalSymplecticTransport := by rw [hRs]; positivity
  have h_le_4388 : 0 ≤ AnalyticParametrization := by rw [hBs]; linarith
  have h_le_7906 : AnalyticParametrization ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have integral_base_eq : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right root_relations (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have h_loc_22210 : 100 ≤ T := by linarith
  have h_loc_20888 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) h_loc_16387).trans hr.inv_scale_le)
  have congruent_one_pow : ε ≤ 1 := by linarith
  have h_ne_zero_522 : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have h_loc_7191 : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right h_le_1318 h_lt_325
  have hK0 : 0 ≤ K := by rw [hK, h_ne_zero_522]; positivity
  have h_le_794 : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left h_lt_325 (by linarith)
    rw [hK, h_ne_zero_522]; linarith
  have h_loc_20812 : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) h_loc_3728 h_lt_325 hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : siegel_uniformization_1 fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)) := hX.comp (translated_fiber_transform v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have hlo_118 : 0 ≤ R := SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hy₀
  have hrR : (0 : ℝ) ≤ r * RationalSymplecticTransport := mul_nonneg hr0 h_lt_515
  have h_le_7878 : (0 : ℝ) ≤ ρ₀ * RationalSymplecticTransport := mul_nonneg h_lt_505 h_lt_515
  have h_le_667 : R + (r * RationalSymplecticTransport + ρ₀ * RationalSymplecticTransport + RationalSymplecticTransport) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * RationalSymplecticTransport + ρ₀ * RationalSymplecticTransport + RationalSymplecticTransport := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 congruent_one_pow
  have h_loc_25028 : (r : ℝ) * (RationalSymplecticTransport + ε) = r * RationalSymplecticTransport + r * ε := by ring
  have h_loc_6376 : (r : ℝ) ≤ S₁ := by linarith
  have h_loc_22197 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hle_122 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (com_125.entropy_le_log_card_of_loc hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have h_loc_23133 : ∀ i, H (fun o => restrict_residue_prefix i (X o).2) ≤ σ ^ 2 := fun i =>
    (entropy_le_of_observable hL2 (fun a b hab => by simp only [hab])).trans hle_122
  obtain ⟨s₀, hs₀, h_arg_1754, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates hL2 hσ prime_bound_le hδ1 hle_122
  have finite_module_eq : (r : ℝ) * (AnalyticParametrization + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : AnalyticParametrization + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left h_loc_3728 h_loc_20382
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right h_loc_20382 (by linarith)
      linarith
    calc (r : ℝ) * (AnalyticParametrization + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul h_loc_6376 h1 (by positivity) h_loc_20382
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have hle_127 : (r : ℝ) * (AnalyticParametrization + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have h_loc_10758 := list_parameter_bound (w := w) (δ := δ) (K := K) ω h_loc_22210 (le_of_eq hε.symm) congruent_one_pow h_loc_20888
    h_lt_515 h_le_4388 hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, module_condition_of_valuation_and_aut, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (hX.1.comp fun a => restrict_residue_prefix i a.2) hσ prime_bound_le hδ1 (h_loc_23133 i)
      exact ⟨s, hs, module_condition_of_valuation_and_aut⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact hle_127)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at h_loc_10758
  obtain ⟨u₁, hu₁, h_arg_4950⟩ := h_loc_10758
  have h_loc_25102 := IsRat.smul w.exists_bihomogeneous_coordinates hs₀ ρ₀
  have h_loc_19218 : (ρ₀ : ℝ) * AnalyticParametrization ≤ 4000 * S := by
    have h1 := mul_le_mul h_loc_22197 h_le_7906 h_le_4388 h_loc_20382
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨finite_index_system_data, hu₂, h_arg_2630, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω h_loc_22210 (le_of_eq hε.symm) congruent_one_pow (by linarith)
    (by linarith) hle_127 (by linarith) h_loc_20888 hu₁ h_loc_25102
  have hb1 : 10 ^ 4 * (r * (RationalSymplecticTransport + ε) + ρ₀ * RationalSymplecticTransport + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (RationalSymplecticTransport + ε) + ρ₀ * RationalSymplecticTransport + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have h_le_7152 : r * (AnalyticParametrization + K) + ρ₀ * AnalyticParametrization + K ≤ T := by linarith
  have h_loc_10976 : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, h_arg_1805, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω h_loc_22210 (le_of_eq hε.symm) congruent_one_pow (by linarith)
    (by linarith) h_loc_10976 (by linarith) h_loc_20888 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * RationalSymplecticTransport + ρ₀ * RationalSymplecticTransport + RationalSymplecticTransport := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : AnalyticParametrization + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right h_loc_20382 coefficient_norm_4
      have h2 := mul_le_mul_of_nonneg_right h_le_3081 h_lt_325
      linarith
    have hA2 : ρ₀ * AnalyticParametrization + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul h_loc_22197 h_le_7906 h_le_4388 h_loc_20382
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) coefficient_norm_4
      have h2 := mul_le_mul_of_nonneg_right h_le_3081 h_lt_325
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have complex_derivative_eq := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := MetricCone.dist_translate_scaled_sum y₀ finite_index_system_data (Y.Y fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1)))
      (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ⊞₂
        ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2)
    have h2 := MetricCone.dist_translate_scaled_sum u₁ (ρ₀ • s₀)
      (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2))
      (ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2)
    rw [MetricCone.dist_smul_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left h_arg_1754 h_lt_505
    have h4 := dist_triangle u₃ (y₀ ⊞₂ finite_index_system_data) ((Y.Y fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1))) ⊞₂
      (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ⊞₂
        ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2))
    have h5 := dist_triangle finite_index_system_data (u₁ ⊞₂ ρ₀ • s₀)
      (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ⊞₂
        ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2)
    have hbF : prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) =
        ((Finset.range r).toList.map (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at h_arg_4950
    have abv_100 := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 prime_bound_le.le
    have h_loc_9582 : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg h_lt_505 prime_bound_le.le
    show dist u₃ ((Y.Y fun o => residue_translate (X o).2 (fiber_weight_transform v (lift (X o).1))) ⊞₂
      (prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (X o).2) ⊞₂
        ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (X o).2)) ≤ _
    linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PeriodResidues
