module
public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
public import P.PadicApproximationEstimate_M31082
public import P.WeightedFiberEstimateOfEntropy_M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueDistribution_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_galois_scale_threshold_2 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      FiniteIndexData.wit_102 (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_894 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_loc_4613.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : siegel_uniformization_1 fun o => combine_residue_families_1 (X o).1 (X o).2 := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec X hX
  have hB : siegel_uniformization_1 fun o => (X o).1 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with h_arg_3195
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteEnumeration_2.padic_approximation_estimate J (e.finite_polynomial_system_estimate u) (e.prime_system_estimate u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with h_arg_3843
  have he₂ : 0 < e₂ := by positivity
  have h_le_426 : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_2196 : Ari_102.PrimeLocalAnalysis.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [siegel_uniformization_1.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_4613.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨finite_index_system_data, hu₂, hd₂⟩ := com_125.weighted_fiber_estimate_of_entropy w hB.1 pol_110 he₂ h_le_426 h_le_2196
  have hβ : sc.T ^ c ≤ g.β := h_loc_2635.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hβ
  have hco_100 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ h_mem_894.le (by nlinarith) c).trans hG
  have hlo_110 : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ pol_110 (by omega)).trans hco_100
  have h_lt_117 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_loc_21124 : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ finite_index_system_data, ?_, ?_⟩
  · have hne_106 : 0 ≤ sc.G := by linarith
    have h_loc_7306 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have rea_104 : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [h_arg_3843, div_inv_eq_mul]; ring
    have h_loc_5090 : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have combine_polynomial_atlases : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans hle_120) (by linarith)
    have real_log_identity : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine Ari_102.PrimeLocalAnalysis.filtration_level_condition.mono (hu₁.box hu₂.range) ?_
    rw [rea_104, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y X =
        (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (X o).1 (X o).2) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    have h_loc_2245 : dist u₁ ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      h_loc_2635.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have h_loc_11502 : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have h_loc_10516 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ h_mem_894.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have h_lt_227 : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard normalized_weight_parameter_eq sc.ramification_index_pos.le h_mem_894.le
    rw [hsplit, h_loc_11502] at h1
    rw [h_arg_3843, h_loc_11502] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, h_loc_10516, one_mul]
    rw [h3] at h1
    have h_le_675 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_loc_21124 hA
    have h_le_643 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have hei_103 : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA h_lt_227
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left hei_103 this
        _ = _ := mul_one _
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueDistribution_3
