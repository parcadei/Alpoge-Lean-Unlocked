module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisPowerSeriesBound_M56326
public import P.UniformizationOfEncodingBounds_M69489
public import P.Place_M18843
public import P.EqZeroOfDerivationRelation_M87397
public import P.NormKroneckerEqMul_M07387
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_basis_vanishing_and_distance_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m a q → siegel_uniformization_1 X →
      E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 a q X)) = 0 ∧ dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 a q X)) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := exists_uniform_different_bound_1 (L := L)
  refine ⟨c, fun E hE m q _ a X h_loc_15316 hX => ⟨(E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.A • E.ℛ.pow_100 a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X h_loc_15316 hX
  have int_109 : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h0 := matrix_norm_nonneg (E.ℛ.pow_100 a q X)
  have hn : isi_100 (E.ℛ.pow_100 a q X) ≤ E.Z := by nlinarith
  have hc' : isi_100 (E.ℛ.pow_100 a q X).exists_maximal_ideal_of_valuation ≤ isi_100 (E.ℛ.pow_100 a q X) := by
    have h2 := Mri_100.centered_norm_sq (by rw [Fin_101.weight_integral_eq_double_sum]; exact E.w.W.mass) (E.ℛ.pow_100 a q X)
    have h3 := matrix_norm_nonneg (E.ℛ.pow_100 a q X).exists_maximal_ideal_of_valuation
    nlinarith [sq_nonneg (E.ℛ.pow_100 a q X).mul_volume_ball_le_lintegral_of_circle_average]
  calc dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 a q X)) ProjectiveKobayashiChain.o = isi_100 (E.A • E.ℛ.pow_100 a q X).exists_maximal_ideal_of_valuation :=
        E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value _
    _ = E.A * isi_100 (E.ℛ.pow_100 a q X).exists_maximal_ideal_of_valuation := by rw [Mri_100.filtration_value_smul, gauss_valuation_smul]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem bounded_galois_parameter_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : PolynomialListBounds L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.galois_index_step x = E.galois_index_step y → x = y) →
      (∀ V, E.conjugate_index_1 g V ≤ r₀) → E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem g) q → E.RelativeDifferentialPointData m r₀ q → siegel_uniformization_1 X → E.S.compact_chart_density_gluing n = 0 →
      dist n ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := arithmetic_parameter_bound_2 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq h_loc_18428 h_loc_15316 h_le_8100 hX hvol hdist => ?_⟩
  classical
  have h_loc_23494 : ∀ f : PolynomialListBounds L, E.frame_vanishing_and_independence (fun τ j k => if k < f τ j then 1 else 0) = E.exists_multiple_of_eigenvalue_mem f := by
    intro f
    funext τ k μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have house_zero_2 : ∀ f : PolynomialListBounds L, (∀ τ, ∀ j < E.preserves_product_and_polynomial, f τ j = 0) → E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem f) q X) n = 0 := by
    intro f hf
    have e : E.exists_multiple_of_eigenvalue_mem f = 0 := by
      funext τ k μ
      simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.exists_alg_closed_valuation_extension.eq_zero_of_derivation_relation n
  set v : PrimeSumParameters_1 L := fun τ j k => if k < g τ j then 1 else 0 with wed_100
  have h_loc_17970 : E.frame_vanishing_and_independence v = E.exists_multiple_of_eigenvalue_mem g := h_loc_23494 g
  have hu := hc E hE m r₀ q v g X n hm h_loc_15316.2.2.1 h_loc_15316.2.1 hr hg (by rw [h_loc_17970]; exact h_loc_15316.2.2.2.1)
    (fun τ j μ => by rw [h_loc_17970]) h_loc_18428 h_loc_15316.2.2.2.2 h_le_8100 hX hvol hdist
  rw [h_loc_17970] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.galois_index_step) (t := E.configuration_weight_sum)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set h_loc_19474 : PolynomialListBounds L := fun τ j => if E.galois_index_step (τ, j) = V then g τ j else 0 with hgV
  have hres : E.transform_prime_data v V = fun τ j k => if k < h_loc_19474 τ j then 1 else 0 := by
    funext τ j k
    simp only [BlowupSequenceOpenCover.transform_prime_data, wed_100, hgV]
    by_cases hV : E.galois_index_step (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, h_loc_23494]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, h_arg_8244⟩ := hex
    have h_mem_900 : E.galois_index_step x₀ = V := (Finset.mem_filter.1 hx₀).2
    have bounded_field_representation_one : h_loc_19474 = galois_polynomial_bounds x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, galois_polynomial_bounds]
      by_cases h_le_8167 : (τ, j) = x₀
      · subst h_le_8167
        simp [h_mem_900]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => h_le_8167 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra eva_108
          exact h_le_8167 (huniq (τ, j) x₀ eva_108 h_arg_8244 (hV.trans h_mem_900.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, bounded_field_representation_one]
    · intro x hx eva_108
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact eva_108 (huniq x x₀ h h_arg_8244 ((Finset.mem_filter.1 hx).2.trans h_mem_900.symm))
      rw [hgx]
      exact house_zero_2 _ fun τ j _ => by simp [galois_polynomial_bounds]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [house_zero_2 h_loc_19474 ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (house_zero_2 _ fun τ j _ => by simp [galois_polynomial_bounds]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
