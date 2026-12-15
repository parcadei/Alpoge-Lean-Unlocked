module
public import P.LargeScaleUniformEstimate_M53687
public import P.FiniteWeightedFiberBound_M01786
public import P.SiegelUniformizationCoordinate_M48199
public import P.PrimeWeightBoundOfUniformEstimate_M26905

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

private theorem witt_complexity_bound_of_radius_le {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) {R B o ρ : ℝ}
    (h : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R B o) (hρ : R ≤ ρ) : FiniteIndexData.wit_102 y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, Ari_102.PrimeLocalAnalysis.filtration_level_condition.indexed_presentation_estimate hu.range hρ, hd⟩

private theorem logarithmic_product_bound_1 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have hne_106 : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have integral_polynomial_data_1 : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have h_loc_16074 : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg h_loc_16074
  have exh_100 : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have lie_103 : 0 ≤ N := by linarith
  have real_log_identity : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_7418 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have h_le_7632 : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul real_log_identity hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have hlo_121 : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hlo_121 hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left h_le_7632 (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem exists_induction_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      FiniteIndexData.wit_102 (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u) ρ (sc.T ^ c₁)⁻¹ ∧
      FiniteIndexData.wit_102 (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_loc_21981, h_loc_17017⟩ := large_scale_uniform_estimate hS c₁
  refine ⟨max h_loc_21981 (c₁ + 2), fun c hc w sc g hR hβ Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 J u hu ρ hρ => ?_⟩
  have h_loc_23921 := h_loc_17017 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H h_loc_4613 J u hu
  refine ⟨?_, witt_complexity_bound_of_radius_le _ h_loc_23921.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have pol_110 : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_loc_4613.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set bounded_range_condition := Fintype.card σ + 1 with h_le_7275
  have h_loc_6673 : (bounded_range_condition : ℝ) ≤ sc.T + 1 := by rw [h_le_7275]; push_cast; linarith
  have h_loc_10123 : (1 : ℝ) ≤ bounded_range_condition := by rw [h_le_7275]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (X o) := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (X o) α := fun α =>
    siegel_uniformization_coordinate_3 (X := fun α o => e.finite_polynomial_system_estimate u (X o) α) hXs α
  obtain ⟨h_loc_15843, -⟩ := w.finite_weighted_fiber_bound Finset.univ (N := bounded_range_condition) (by rw [h_le_7275, Finset.card_univ]; omega)
    (by rw [h_le_7275]; omega) (fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (h_loc_2770 α)) (fun α _ => (J α).approx _ (h_loc_2770 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((logarithmic_product_bound_1 (by linarith) he he1 h_loc_10123 (by linarith) rfl).trans sc.bound_trans_eq)
  simp only [one_smul] at h_loc_15843
  obtain ⟨y, hy, hd⟩ := h_loc_15843
  refine ⟨y, Ari_102.PrimeLocalAnalysis.filtration_level_condition.indexed_presentation_estimate hy.range ?_, hd.trans ?_⟩
  · have hne_106 : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have h_loc_18399 : (bounded_range_condition : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((bounded_range_condition : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have h_mem_894 : 0 < sc.T := by linarith
    have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 ?_))
      exact le_trans (le_max_right _ _) hc
    have h_le_6587 : 20 * (bounded_range_condition : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (bounded_range_condition : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul h_le_6587 normalized_weight_parameter_eq he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages
