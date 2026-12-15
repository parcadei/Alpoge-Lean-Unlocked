module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.LocalComponentLifting_M51577
public import P.ExistsUniformPolynomialThreshold_M09583
public import P.FrameMatrixMulApplyMono_M48652
public import P.WeightedFiberEstimateOfEntropy_M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureSum_1

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

private theorem subgradient_estimate_of_antitone {G T a S Λ : ℝ} (hG : 100 ≤ G) (adj_101 : 0 ≤ T) (hle_120 : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hne_106 : 0 < G := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have differential_eq : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have h_loc_6070 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have integral_extension_eq : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have analytic_germ_condition_holds : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) analytic_germ_condition_holds
    have add_le_mul_add_div : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [add_le_mul_add_div]
    linarith
  have h_lt_1192 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX h_lt_1192 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h_le_3817 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem exists_endpoint_scale_exponent (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) →
          dist (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z)))
            ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
              (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ witt_lift_matrix_condition (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := PrimeConeMeasure.exists_uniform_polynomial_threshold (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR h_mem_1191 Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ bounded_field_representation hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have h_loc_24255 : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) :=
    FiniteIndexData.uniformization_comp_1 (combine_residue_coordinates_spec (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR h_mem_1191 e st m l L q₀ N Q bounded_field_representation hCS J u hu _ hX
  have pol_110 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have adj_101 : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with h_arg_1638
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have h_lt_160 : 0 < a⁻¹ := inv_pos.mpr ha0
  have h_le_6346 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ harnack_imaginary_part
  have h_loc_2730 : siegel_uniformization_1 B' := hU.exists_level_three_translate
  have h_loc_20694 : Loc B' := h_loc_2730.1
  have h_le_2196 : H B' ≤ sc.T ^ 2 := by
    rw [siegel_uniformization_1.H h_loc_2730]
    have hcard : (Fintype.card (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.pointwise_pos α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := weighted_fiber_estimate_of_entropy w h_loc_20694 (N := sc.T) (e := a⁻¹) (by linarith) h_lt_160 h_le_6346 h_le_2196
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have tan_101 : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_lt_1192 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have h_le_6888 : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have h_le_5141 : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have polynomial_relation_iff : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
    have differential_eq : 1 ≤ sc.G ^ 2 := by nlinarith
    have shifted_commutator_sandwich_eq_zero : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right polynomial_relation_iff ha0.le
    have mul_106 : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) harnack_imaginary_part
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 1 ≤ sc.G ^ 2 * a := le_trans differential_eq mul_106
    nlinarith
  have M := w.polynomial_exception_bound hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) h_lt_160 h_lt_1192 h_le_6888
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq h_lt_160.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.bound_trans_eq
    have he0 := sc.ramification_index_pos
    have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 normalized_weight_parameter_eq
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) h_loc_24255
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have h_loc_13512 := subgradient_estimate_of_antitone (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) adj_101.le hle_120
    harnack_imaginary_part hS0 h_le_5141 hΛ
  have h_le_3817 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have hme_102 : 0 < sc.T ^ c₁ := by positivity
    have h_loc_10277 : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_arg_1638, pow_add]
    have h_le_6690 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [h_loc_10277]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ h_le_1176 h_le_5527 E hE
  rw [residue_map_valuation_matrix P h_loc_20694, hsq] at h2
  have hY : (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z) =
      (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := by
    show (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = _
    rw [one_smul]
  rw [hY, (w.core P).map_pair_add, (w.core P).map_valuation_matrix_of_loc h_loc_20694]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((dist_translate_scaled_sum _ _ _ _).trans
    (add_le_add (h1 h_le_1176 E hE) (dist_self _).le))) ?_)
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureSum_1
