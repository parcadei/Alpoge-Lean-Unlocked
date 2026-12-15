module

public import P.ExistsResidueSpecialization_M80458
public import P.PowerBasisBoundedProduct_M31659
public import P.BoundedProductAdd_M23111
public import P.BoundedProductRingOfHeight_M92464
import P.IntegralBoundLeOne_M09622
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.FiltrationSumProjection_M65838
import P.ResidueWeightEqSucc_M71103

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.AdelicMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem bounded_product_ring_mono {w : Quantitative_1.FlatUltrafilterModel L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : BoundedProductRing w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : BoundedProductRing w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', filtration_level_condition.mono hz' hρ, hd.trans ho⟩

private theorem bounded_product_ring_sum_character {w : Quantitative_1.FlatUltrafilterModel L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, BoundedProductRing w.toExt ρ o (u i)) : BoundedProductRing w.toExt (s.card * ρ) (s.card * o) (prime_power_fiber_scaling_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, BoundedProductRing w.toExt ρ o (u i)) →
      BoundedProductRing w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, AverageEstimates.zero_mem_filtration_zero (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact EquivariantArithmeticFamily.bounded_product_add hx hr
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem projection_weighted_sum_eq_zero {w : Quantitative_1.FlatUltrafilterModel L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, Mri_100.filtration_sum_projection, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold prime_power_fiber_scaling_finset_sum
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem cone_norm_le_add_dist {w : Quantitative_1.FlatUltrafilterModel L} (x y : w.W.M.F) : isi_100 x ≤ isi_100 y + dist x y := by
  have h0 : ∀ z : w.W.M.F, isi_100 z = dist 0 z := fun z => by rw [← dist_add_right_1 (0 : w.W.M.F) z, zero_box_add_1]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem joint_coordinate_measure : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → galois_weight_type L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, characteristic_locus → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, siegel_uniformization_1 (X i)) → (∀ j, siegel_uniformization_1 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.ultrafilter_bounded ((prime_power_fiber_scaling_finset_sum Finset.univ fun i => s i • E.ℛ.pow_100 (a i) (q i) (X i)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ fun j => t j • witt_lift_matrix_condition E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := power_basis_bounded_product (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) ≤ E.Z := zero_le_one.trans map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have ten_101 : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ map_zeta_ratio (hk.trans (le_max_right _ _))).trans hZT
  have h_loc_20097 : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.number_field_measure_eq 4
      _ ≤ E.sc.T := ten_101 4 (by omega)
  have h_le_1571 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.number_field_measure_eq]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := ten_101 _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have h_loc_23255 : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_le_1065 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg adj_101.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_diff κ) h_le_1065 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact ten_101 _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt pol_110
  have h_loc_17881 : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt adj_101.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      BoundedProductRing E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.pow_100 (a i) (q i) (X i)) :=
    fun i _ => EquivariantArithmeticFamily.bounded_product_smul (hs i) (hc₀ E h_loc_16118 m (q i) (a i) (X i) (hF i) (hX i))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j ∈ (Finset.univ : Finset μ),
      BoundedProductRing E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • witt_lift_matrix_condition E.w.W (Y j)) := by
    intro j _
    refine EquivariantArithmeticFamily.bounded_product_smul (ht j) (ArithmeticMeasure_4.bounded_product_ring_of_height E.w (hY j).1 h_loc_20097 ?_)
    rw [(hY j).H]
    exact (hΓ j).trans h_loc_23255
  have h_le_663 := EquivariantArithmeticFamily.bounded_product_add (bounded_product_ring_sum_character _ _ hrd) (bounded_product_ring_sum_character _ _ exists_ad_nilpotent_eigenvector_of_row_pairings)
  rw [Finset.card_univ, Finset.card_univ] at h_le_663
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have h_loc_17465 : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_loc_17465 (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)).trans (by linarith)
  unfold BlowupSequenceOpenCover.ultrafilter_bounded projective_point_field_condition
  refine ⟨⟨?_, ?_⟩, bounded_product_ring_mono h_le_663 (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.pow_100 (a i) (q i) (X i)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      intro i _
      have hmem : (E.ℛ.pow_100 (a i) (q i) (X i), E.ℛ.pow_100 (a i) (q i) (X i)) ∈ finite_ball_pairs E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.pow_100 (a i) (q i) (X i)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.indep.size _ _ hmem).1.1
      rw [Mri_100.residue_weight_eq_succ, h0, mul_zero]
    have par_101 : ∀ j ∈ (Finset.univ : Finset μ), (t j • witt_lift_matrix_condition E.w.W (Y j)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      intro j _
      have h0 : (witt_lift_matrix_condition E.w.W (Y j)).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local (hY j).1)).1
      rw [Mri_100.residue_weight_eq_succ, h0, mul_zero]
    rw [Mri_100.filtration_sum_projection, projection_weighted_sum_eq_zero _ _ hm1, projection_weighted_sum_eq_zero _ _ par_101, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := h_le_663
    have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (E.w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact E.w.W.mass
    have h_loc_10360 := AverageEstimates.height_le_of_filtration h_loc_18941 (by positivity) hz'
    refine (cone_norm_le_add_dist _ z').trans ?_
    linarith

end ExtendedRiemannHypothesis_1.AdelicMeasure

end
