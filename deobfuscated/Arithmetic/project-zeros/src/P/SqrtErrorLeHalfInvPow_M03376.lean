module
public import P.PrimeUltrascaleBounds_M93821
public import P.UniformCoordinatePairs_M10275
public import P.ExistsUniformGaloisScaleExponent_M02497
public import P.UniformEntropyEqSumLog_M92790
public import P.SiegelProjectionBound_M30320
public import P.ProjCoordinateEq_M26956

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem sqrt_error_le_half_inv_pow {t h e o : ℝ} (c₁ : ℕ) (ht : 100 ≤ t) (log_height_linear_family : 0 ≤ h) (hh : h ≤ t ^ 2)
    (he : e ≤ (t ^ (2 * c₁ + 3))⁻¹) (ho : o ≤ (t ^ (2 * c₁ + 3))⁻¹) :
    e + √(2 * o + 2 * e * √h) ≤ (t ^ c₁)⁻¹ / 2 := by
  have exc_101 : 0 < t := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hx0 : 0 < (t ^ c₁)⁻¹ := by positivity
  have hx1 : (t ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ mem_base_of_mem_dvr_localizations)
  have hs0 : 0 < t⁻¹ := by positivity
  have hs1 : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ exc_101.ne'
  have hε : (t ^ (2 * c₁ + 3))⁻¹ = (t ^ c₁)⁻¹ ^ 2 * t⁻¹ ^ 3 := by
    rw [show 2 * c₁ + 3 = c₁ * 2 + 3 by ring, pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  rw [hε] at he ho
  set x := (t ^ c₁)⁻¹ with hx
  set s := t⁻¹ with hs
  have hsq : √h ≤ t := by
    calc √h ≤ √(t ^ 2) := Real.sqrt_le_sqrt hh
      _ = t := Real.sqrt_sq exc_101.le
  have h_loc_20222 := Real.sqrt_nonneg h
  have hε0 : 0 ≤ x ^ 2 * s ^ 3 := by positivity
  have combine_arithmetic_bounds : 2 * o + 2 * e * √h ≤ (2 * x * s) ^ 2 := by
    have h1 : e * √h ≤ x ^ 2 * s ^ 3 * t := by
      calc e * √h ≤ x ^ 2 * s ^ 3 * √h := mul_le_mul_of_nonneg_right he h_loc_20222
        _ ≤ x ^ 2 * s ^ 3 * t := mul_le_mul_of_nonneg_left hsq hε0
    have h2 : x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 := by
      calc x ^ 2 * s ^ 3 * t = x ^ 2 * s ^ 2 * (s * t) := by ring
        _ = x ^ 2 * s ^ 2 := by rw [hst, mul_one]
    have h3 : x ^ 2 * s ^ 3 ≤ x ^ 2 * s ^ 2 := by
      have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg x)
    nlinarith
  have scaled_root_bound : √(2 * o + 2 * e * √h) ≤ 2 * x * s := by
    calc √(2 * o + 2 * e * √h) ≤ √((2 * x * s) ^ 2) := Real.sqrt_le_sqrt combine_arithmetic_bounds
      _ = 2 * x * s := Real.sqrt_sq (by positivity)
  have h4 : x ^ 2 * s ^ 3 ≤ x * s := by
    have hxs : 0 ≤ x * s := by positivity
    have : x * s ^ 2 ≤ 1 := by nlinarith
    calc x ^ 2 * s ^ 3 = (x * s) * (x * s ^ 2) := by ring
      _ ≤ (x * s) * 1 := mul_le_mul_of_nonneg_left this hxs
      _ = x * s := mul_one _
  have h5 : x * s ≤ x / 100 := by
    calc x * s ≤ x * (1 / 100) := mul_le_mul_of_nonneg_left hs1 hx0.le
      _ = x / 100 := by ring
  linarith

theorem exists_endpoint_scale_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : RationalUltrascale) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.InvariantPairApproximation sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → FiniteMeasureScaleBounds c₀ sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      multiplicity_scale_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 →
      FiniteIndexData.SquareCornerBounds (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N)
        (box_siegel_family_1 e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u N) ((sc.T ^ c₁)⁻¹ / 2) := by
  obtain ⟨eventually_one_le_weighted_norm_sq, hcu⟩ := ExponentialMoments.exists_galois_measure_threshold hS (2 * c₁ + 3)
  obtain ⟨cf, hcf⟩ := ExponentialMoments.exists_uniform_galois_scale_exponent hS (2 * c₁ + 3)
  refine ⟨max eventually_one_le_weighted_norm_sq cf, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ hR₂ hQ₂ h_loc_20140 weight_difference_bound Z int_109
  have h_le_1168 : eventually_one_le_weighted_norm_sq ≤ c := le_trans (le_max_left _ _) hc
  have h_le_3756 : cf ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨B', hB', h_loc_24924⟩ := exists_independent_subset_rank_bound (Box Q) int_109.1
  have h_mem_481 : siegel_uniformization_1 (exi_114 B' Z) := uniform_pair_iff.2 ⟨hB', int_109, h_loc_24924⟩
  obtain ⟨D, hD, h_loc_6939⟩ := exists_independent_subset_rank_bound (Box Q₂) h_mem_481.1
  have h_loc_6066 : siegel_uniformization_1 (exi_114 D (exi_114 B' Z)) := uniform_pair_iff.2 ⟨hD, h_mem_481, h_loc_6939⟩
  have hU : siegel_uniformization_1 fun o => (B' o, Z o, D o) :=
    siegel_uniformization_1.comp h_loc_6066 (f := fun p : Box Q₂ × (Box Q × Box N) => (p.2.1, p.2.2, p.1))
      (uniform_fibers_of_equiv
        { toFun := fun p => (p.2.1, p.2.2, p.1), invFun := fun p => (p.2.2, p.1, p.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  let ι : Box Q → Box Q₂ := fun b α => ((b α).val : ZMod (Q₂ α))
  have h_loc_9831 : siegel_uniformization_1 (exi_114 (fun o => D o + ι (B' o)) Z) := by
    obtain ⟨h_le_8646, -, hind⟩ := uniform_pair_iff.1 (siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_6066 (fun p => ι p.1))
    exact uniform_pair_iff.2 ⟨h_le_8646, int_109, hind.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_loc_12591 : (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z =
      filtration_level_condition_bounded_filtration_map Z ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
    rw [box_siegel_family_1, Inv_100.proj_coordinate_eq _ B' Z h_mem_481]
    show filtration_level_condition_bounded_filtration_map Z ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => B' o) = _
    rw [one_smul]
  have h_loc_30 : (box_siegel_family_1 e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u N).Y Z =
      filtration_level_condition_bounded_filtration_map Z ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (D o + ι (B' o)) (Z o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => D o + ι (B' o))) := by
    rw [box_siegel_family_1, Inv_100.proj_coordinate_eq _ _ Z h_loc_9831]
    show filtration_level_condition_bounded_filtration_map Z ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (D o + ι (B' o)) (Z o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => D o + ι (B' o)) = _
    rw [one_smul]
  have hX₁ : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  have hX₂ : siegel_uniformization_1 fun o => combine_residue_families_1 (D o + ι (B' o)) (Z o) := siegel_uniformization_1.comp h_loc_9831 combine_residue_coordinates_spec
  have period_pairing_add_left_1 := bou_100.mono ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).fix _ hX₁)
    (Z' := exi_114 B' Z) (fun _ _ h => by rw [show B' _ = B' _ from congrArg Prod.fst h,
      show Z _ = Z _ from congrArg Prod.snd h])
  have h_loc_6077 := bou_100.mono ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).fix _ hX₂)
    (Z' := exi_114 (fun o => D o + ι (B' o)) Z) (fun _ _ h => by
      rw [show D _ + ι (B' _) = D _ + ι (B' _) from congrArg Prod.fst h, show Z _ = Z _ from congrArg Prod.snd h])
  have hd := hcu c h_le_1168 w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J u hu sc₂ Q₂ J₂ hω hn hlo hY hT he hG₂ hτ
    (max eventually_one_le_weighted_norm_sq cf) (le_max_left _ _) hR₂ hQ₂ h_loc_20140 weight_difference_bound B' Z D hU
  have hip := hcf c h_le_3756 w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J u hu B' Z h_mem_481
  have hs := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.siegel_projection_bound w.A hU ι ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).mean _ hX₁) period_pairing_add_left_1
    ((siegel_family_product e (fun α => (J₂ α).toEquivariantApproximation.toInv_100) u).mean _ hX₂) h_loc_6077 hd hip
  have h_mem_1333 := ResidueBoxes.uniform_entropy_eq_sum_log int_109
  have h_le_2196 := ResidueBoxes.uniform_entropy_eq_sum_log hB'
  have log_height_add_le_of_finrank_le := ResidueBoxes.finite_ball_modulus_estimate h_loc_4613 int_109 hB'
  have lie_103 : 0 ≤ ∑ α, Real.log (N α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  have h_ne_zero_368 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _
  rw [h_loc_12591, h_loc_30]
  refine hs.2.1.trans (sqrt_error_le_half_inv_pow c₁ sc.hundred_le_thirtieth_power ?_ ?_ le_rfl le_rfl)
  · rw [h_le_2196]; exact h_ne_zero_368
  · rw [h_mem_1333] at log_height_add_le_of_finrank_le; linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm
