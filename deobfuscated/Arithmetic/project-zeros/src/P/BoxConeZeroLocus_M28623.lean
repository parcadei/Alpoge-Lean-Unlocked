module

public import P.AdjointInvariantProjector_M93831
public import P.UniformFamilyProfileBound_M99911
public import P.ProjectionColoringZeroOfComponents_M05730
public import P.FinsetSumMem_M44888
public import P.ExistsWeightedFiberApproximation_M11466
public import P.NonnegOfInvariantApproximation_M63565
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem adjoint_projector_mono {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {S z : ℝ}
    (h : AdjointInvariantProjector c' sc g S z) : AdjointInvariantProjector c sc g S z := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.one_le_z.trans h.valuation_bound_of_transcendental_ratio)
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h.log_terms_le_fractional_powers.2.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨FiniteMeasureScaleBounds.mono hcc h.log_terms_le_fractional_powers, h.one_le_z, h.valuation_bound_of_transcendental_ratio, le_trans (pow_le_pow_right₀ hS1 hcc) h.pow_le_scale_1, h.scale_error_le_fourth_pow,
    h.log_bound_eq, h.filtration_mono, h.exp_le_pow_mul_exp, h.scale_eq_4, le_trans (pow_le_pow_right₀ h_loc_8098 hcc) h.bound_eq_trans⟩

private theorem exists_bounded_coordinate_family (w : FlatUltrafilterModel) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, characteristic_locus → Γ k} (int_109 : joint_observable_condition Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (Z k) (u k)) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 (x := u) fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod (hu k).1, (hu k).2⟩
  exact sum_character_prod_univ_right hK u hmem

private theorem box_cone_zero_locus (A : DenseRationalPlaceSystem) : BoxCone {x : A.M.F | x.mul_volume_ball_le_lintegral_of_circle_average = 0} :=
  ⟨Mri_100.projection_eq_zero_of_galois, fun c u hu => by
    show (c • u).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.residue_weight_eq_succ, show u.mul_volume_ball_le_lintegral_of_circle_average = 0 from hu, mul_zero], fun u hu v wed_100 => by
    show (u ⊞₂ v).mul_volume_ball_le_lintegral_of_circle_average = 0
    rw [Mri_100.filtration_sum_projection, show u.mul_volume_ball_le_lintegral_of_circle_average = 0 from hu, show v.mul_volume_ball_le_lintegral_of_circle_average = 0 from wed_100, add_zero]⟩

private theorem quarter_inv_sq_bounds {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (h_loc_17465 : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have lie_103 : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_le_7875 : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have h_le_6395 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have h_lt_1196 : 0 < S ^ c₁ := pow_pos hS0 _
  have h_le_7239 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have h_le_5608 : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have polynomial_relation_iff : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ polynomial_relation_iff, pow_two, ← mul_assoc, inv_mul_cancel₀ adj_101.ne', one_mul]
      exact h_loc_17465
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ h_lt_1196 h_le_6395
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le h_le_7875 _
    have exh_100 : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul h_loc_17465 (h_le_5608.trans hSc) (by positivity) adj_101.le
        nlinarith [pow_pos adj_101 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have ten_101 : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ pol_110 (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have hlo_102 : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos adj_101 (c₂ + 4)]
      have abv_100 : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left exh_100 (by positivity)
      linarith
    have h_ne_zero_1056 : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg lie_103.le h_ne_zero_1056)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have h_loc_9582 : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left h_le_5608 lie_103.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul h_loc_9582 hlo_102 h (by positivity)
            · nlinarith [mul_pos lie_103 (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem exists_family_scale_exponents (hH : galois_field_measure_condition) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ),
    AdjointInvariantProjector c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.is_ball_bound (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
      w.WeightedFiberEstimate (w.invariant_pair_value N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := ExtendedRiemannHypothesis_1.uniform_family_profile_bound hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 h_loc_17465 X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have first_period_eq : AdjointInvariantProjector c₀ sc g S z := adjoint_projector_mono hc0 hM
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_2220 : (100 : ℝ) ≤ S := hM.one_le_z.trans hM.valuation_bound_of_transcendental_ratio
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_8613 : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_le_8613
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have tan_101 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have ten_101 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ h_loc_8098 hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left ten_101 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let four_to_nine_index : (characteristic_locus → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.invariant_approximation_element J fun α ω => E ω α
  have h_loc_23063 : Eqv four_to_nine_index := by
    intro g' E hE
    show g' • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [smul_finset_sum_character_1]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (siegel_uniformization_coordinate_3 (X := fun α ω => E ω α) hE α)]
    rfl
  have h_ne_zero_772 : ∀ E, siegel_uniformization_1 E → (four_to_nine_index E).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun E hE =>
    (box_cone_zero_locus w.A).prime_power_fiber_scaling_finset_sum fun α _ => (J α).mean _ (siegel_uniformization_coordinate_3 (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, siegel_uniformization_1 E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (four_to_nine_index E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z first_period_eq σ hσ a ha q tan_101 hqz J (fun α ω => E ω α) hE
  have h_loc_20584 : ∀ k, siegel_uniformization_1 (X k) := (joint_iff_marginals_and_independence.mp hX).1
  have hXI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  let eqv_refl : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let sequence_index_bound : Fin N → characteristic_locus → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : siegel_uniformization_1 fun ω i => sequence_index_bound i ω := hX.comp (uniform_fibers_of_equiv eqv_refl)
  have h_loc_4388 : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := (joint_iff_marginals_and_independence.mp hXs).1
  obtain ⟨transfer_invariant_valuation_predicate, I, hId, h_linIndep_45⟩ := joint_observable_condition.exists_reindex_disjoint_dependencies (joint_iff_marginals_and_independence.mp hXs).2
  let h_loc_11917 : Fin N → characteristic_locus → ∀ α : σ, ZMod (q α) := fun i => prime_power_lift_condition_reindex transfer_invariant_valuation_predicate (sequence_index_bound i)
  let h_loc_7291 : Fin N → characteristic_locus → Unit := fun _ _ => ()
  let eval_eq_of_coordinate_change : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have h_loc_6491 : siegel_uniformization_1 fun ω i => h_loc_11917 i ω := hXs.prime_power_lift_condition_reindex transfer_invariant_valuation_predicate
  have hU : siegel_uniformization_1 fun ω i => (h_loc_11917 i ω, h_loc_7291 i ω) := h_loc_6491.comp (uniform_fibers_of_equiv eval_eq_of_coordinate_change)
  have hIn : ∀ i, DependsOn (exi_114 (h_loc_11917 i) (h_loc_7291 i)) (I i : Set prime_measure_index) := fun i ω ω' h =>
    Prod.ext (h_linIndep_45 i h) rfl
  obtain ⟨y, hyR, -, h_loc_14963, -⟩ := exists_rational_uniform_approximation w four_to_nine_index h_loc_23063 h_ne_zero_772 hy₀ hN1 h_loc_11917 h_loc_7291 hU I hIn hId
  have h_loc_9239 : w.invariant_pair_value N J X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i) :=
    exists_bounded_coordinate_family w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (h_loc_20584 k), (J k.1).fix _ (h_loc_20584 k)⟩)
  have hg : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (h_loc_11917 i)) = transfer_invariant_valuation_predicate • prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i) := by
    rw [smul_finset_sum_character_1]
    congr 1
    funext i
    exact (h_loc_23063 transfer_invariant_valuation_predicate (sequence_index_bound i) (h_loc_4388 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.pow_le_scale_1
  obtain ⟨prime_bound_le, hδ1, hdist, hrange, h_le_2133⟩ :=
    quarter_inv_sq_bounds (N := N) (c₁ := c₁) (c₂ := c₂) h_loc_22210 h_loc_2220 hST h_le_8613 hcc hN1 h_loc_17465
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, wed_100, h_loc_15804, -⟩ := weighted_fiber_estimate_finset w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) prime_bound_le hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at wed_100 h_loc_15804
  refine ⟨transfer_invariant_valuation_predicate⁻¹ • v, (IsRat.g w.exists_bihomogeneous_coordinates wed_100 transfer_invariant_valuation_predicate⁻¹).mono hrange h_le_2133, ?_⟩
  rw [h_loc_9239]
  calc dist (transfer_invariant_valuation_predicate⁻¹ • v) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i))
      = dist v (transfer_invariant_valuation_predicate • prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (sequence_index_bound i)) := by
        rw [← dist_smul transfer_invariant_valuation_predicate, smul_inv_smul]
    _ = dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (h_loc_11917 i)) := by rw [hg]
    _ ≤ dist v (prime_power_fiber_scaling_finset_sum Finset.univ y) + dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => four_to_nine_index (h_loc_11917 i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (h_loc_15804.trans hdist) h_loc_14963
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end ExtendedRiemannHypothesis_1.ResidueIntegral

end
