module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
public import P.SeparatedScaleBounds_M23067
public import P.DistReductionZeroLeZero_M58125
public import P.SiegelUniformizationCoordinate_M48199
public import P.RankPreservingEvaluationBound_M62856
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueLogParameters

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem polynomial_parameter_family_bound {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_le_3439 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : indexed_polynomial_family_parameter_condition)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, Inv_100 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_mem_2232 : D ≤ S) (h : ∀ α, FiniteIndexData.cartier_image_condition (F α) R D o) :
    FiniteIndexData.cartier_image_condition (Inv_100.wei_100 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_loc_15161 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α =>
    ((joint_iff_marginals_and_independence (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_loc_15161 α)
  choose u hu hdu using h'
  obtain ⟨v, wed_100, h_loc_17015, -⟩ := simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS h_le_3439 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_2232) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at wed_100 h_loc_17015
  refine ⟨v, wed_100, ?_⟩
  have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_loc_16003 := dist_triangle v (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem weighted_pair_approximation {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : padic_coefficient_condition g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    FiniteIndexData.cartier_image_condition (Inv_100.smul c (FiniteIndexData.exi_108 g hg (Inv_100.wei_100 fun α => Inv_100.smul (wt α) (J α).toEquivariantApproximation.toInv_100)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with h_loc_7129
  set δ : ℝ := (G ^ 2)⁻¹ with h_arg_13908
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hne_106 : 0 < G := by linarith
  have lie_103 : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ continuous_matrix_eq)
  have h_lt_325 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hne_106]
  have h_le_7632 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have h_le_1459 : K ≤ G := by nlinarith
  have ten_101 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ continuous_matrix_eq h
  have exists_square_parameter_configuration : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := ten_101 _ _ h
  have differential_eq : G ≤ G ^ 2 := by simpa using ten_101 1 2 (by norm_num)
  have h_le_1619 : 1 ≤ G ^ 2 := one_le_pow₀ continuous_matrix_eq
  have h_le_5961 : G ≤ G ^ 16 := by simpa using ten_101 1 16 (by norm_num)
  have hr : FiniteIndexData.SeparatedScaleBounds (G ^ 16) (G ^ 2) δ :=
    { bound_refl := by linarith
      power_lower_bound := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans differential_eq
      scale_condition_eq := ten_101 2 16 (by norm_num)
      log_identity := by  rw [← pow_mul]
      inv_scale_le := le_of_eq (one_div _)
      inv_le_one_1 := hδ1
      exists_bounded_degree_coefficients := ⟨sc.ω, by rw [← pow_mul]; exact (ten_101 _ _ (by norm_num)).trans hΛ⟩ }
  have h_loc_9608 : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := exists_square_parameter_configuration 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, FiniteIndexData.cartier_image_condition (Inv_100.smul (wt α) (J α).toEquivariantApproximation.toInv_100) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine FiniteIndexData.cartier_image_condition_mono (FiniteIndexData.cartier_image_smul hr (wt α) (by linarith) differential_eq h_loc_9608
      (fun X hX => (J α).toEquivariantApproximation.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw hne_106.le; linarith
    · have := mul_le_mul_of_nonneg_right hw hne_106.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have h_loc_23519 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have h_le_2121 : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [exists_square_parameter_configuration 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [exists_square_parameter_configuration 2 16 (by norm_num), exists_square_parameter_configuration 13 16 (by norm_num)]
  have h2 := polynomial_parameter_family_bound (S := G ^ 16) (δ := δ) hr.bound_refl
    (by rw [one_div]; exact inv_anti₀ (by positivity) (ten_101 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (ten_101 _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := FiniteIndexData.cartier_image_reindex hg h2

  have hK0 : 0 ≤ K := by linarith
  have h_le_1943 : 0 ≤ K * G := mul_nonneg hK0 hne_106.le
  have hle_102 : 10 ^ 12 * G ≤ G ^ 2 := by simpa using exists_square_parameter_configuration 1 2 (by norm_num)
  have h_loc_870 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using exists_square_parameter_configuration 0 2 (by norm_num)
  have h_le_652 : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 hne_106.le]
  have h_loc_19003 : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have h_le_389 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have h_loc_642 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have h_le_4789 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) h_lt_325
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have h_le_4224 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg lie_103 (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 h_le_4224 (mul_nonneg (by norm_num) hK0)) hL h_lt_325
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have h_le_2594 : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right h_le_1459 (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have h_le_8509 : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right h_le_1459 (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have analytic_norm_bound_eq : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [exists_square_parameter_configuration 14 16 (by norm_num), exists_square_parameter_configuration 4 14 (by norm_num), exists_square_parameter_configuration 2 14 (by norm_num)]
  have h_le_4851 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg lie_103 (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) lie_103) h_le_4224) h_lt_325
    linarith
  have h4 := FiniteIndexData.cartier_image_smul hr c (by linarith) h_loc_642 analytic_norm_bound_eq h3
  refine FiniteIndexData.cartier_image_condition_mono h4 ?_ ?_ ?_
  · have := mul_nonneg lie_103 (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc h_le_4851
    linarith [exists_square_parameter_configuration 16 20 (by norm_num), exists_square_parameter_configuration 13 20 (by norm_num)]
  · have h_loc_3051 : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN h_loc_3051
    have h_loc_15053 : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg lie_103 h_loc_3051; linarith
    have := mul_le_mul_of_nonneg_right     hc h_loc_15053
    have h_loc_21762 : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     h_loc_21762 prime_bound_le.le
    have := mul_le_mul_of_nonneg_right     h1K prime_bound_le.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem uniform_scale_window_estimate : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (v : marked_geometric_fiber),
      FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate v) (siegel_family_of_pair_approximations (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ theta_pow_le_scale_1 κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_3822 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have adj_101 : 0 < sc.T := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_lt_328 : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ h_le_5806 hk).trans theta_pow_le_scale_1).trans hle_120
  set K : ℝ := 2 * Θ ^ 2 with h_loc_10744
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have abv_100 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := h_lt_328 6 (by norm_num)
    norm_num at abv_100 ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have h_le_1350 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [h_loc_10744]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right h_le_1350 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := h_lt_328 8 (by norm_num)
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hE.bound_trans_eq
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [e, h_loc_10744]
    have := mul_le_mul h_loc_6687 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : NormalizedWeightCoordinates κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have h_loc_8932 : (bounded_weighted_family_estimate v : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have key : FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate v) (siegel_family_of_pair_approximations (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact weighted_pair_approximation (Γ := has_bounded_valuation_representation (κ := κ) Q) (fun α : NormalizedWeightCoordinates κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        h_loc_8932 bounded_residue_data (precomp_bijective_preserves_fiber_condition residue_map_bijective) hG hKG hΛ
    | some b =>
      exact weighted_pair_approximation (Γ := has_bounded_valuation_representation (κ := κ) Q) (fun α : NormalizedWeightCoordinates κ m => J α.2) _ K hK1 hcard hwt _
        h_loc_8932 (exists_unique_controlled_labelling b) (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b)) hG hKG hΛ
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_loc_24413 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_1094]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have h_mem_2306 : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ adj_101 (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [h_loc_10744]; ring
  have hlo_101 : 72 * Θ ^ 4 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos adj_101 _
    have h_loc_22349 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast adj_101.le]; norm_num
    have h_loc_20000 : Θ ≤ y := by
      have h_loc_102 : Θ ^ 9 ≤ y ^ 9 := by rw [h_loc_22349]; exact (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans theta_pow_le_scale_1
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 h_loc_102
    rw [Real.rpow_neg adj_101.le, ← hy, div_le_iff₀ adj_101, ← h_loc_22349]
    have h_loc_9582 : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) h_loc_20000 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans h_loc_9582
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact FiniteIndexData.cartier_image_condition_mono key h_loc_24413 le_rfl (hsum.trans hlo_101)

end ExtendedRiemannHypothesis_1.Filter.ResidueLogParameters
