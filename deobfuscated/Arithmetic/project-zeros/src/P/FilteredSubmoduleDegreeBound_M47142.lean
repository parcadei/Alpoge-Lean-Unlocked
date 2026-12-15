module
public import P.WittGaloisParameters_M21911
public import P.GaloisFieldMeasureCondition_M09036
public import P.UniformBasisCoordinates_M00621
public import P.BilinearFormLowerBound_M42036
public import P.ResidueDistanceBilinearForm_M36043
public import P.UniformOfCoordinateExtension_M43038

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtered_submodule_degree_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r F → ∀ h_loc_20758 : ℕ, cF ≤ h_loc_20758 → ∀ (K : WittGaloisParameters E m r F h_loc_20758) (j : Fin 2),
      galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758 _ K j
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have nor_101 : 2 ≤ E.nat_matrix_to_real := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_le_4551 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hE.1))
  have hn : K.G.n = r := K.n_eq
  have form_nonneg_of_mem : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have h_loc_1352 : K.C.frame_vanishing_and_independence (K.G.n - 0) = E.exists_multiple_of_eigenvalue_mem (F r) := by
    rw [Nat.sub_zero, K.frame_eq_eigenvalue_data K.G.n le_rfl, hn]
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem (F r)) := by
    rw [← K.frame_eq_eigenvalue_data r hrn]; exact K.inertia_action_of_finite_order r hrn
  have h_loc_19743 : SmallRangeSequence E.w E.sc m (K.G.M 0) := (K.adm 0 form_nonneg_of_mem).2
  have h_loc_10578 : siegel_uniformization_1 (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) :=
    com_125.Field.IntegralBasisPrimeParameters.uniform_basis_coordinates K.G (Nat.zero_le _)
  set frame_residual := E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.M i)
    (fun o => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M i) (K.G.exi_138 i o)) with hf
  have h_loc_10644 : matrix_family_bilinear_form (galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence) frame_residual ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0)
        (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω))) := by
    simp only [BlowupSequenceOpenCover.commute_or_bounded_common_multiple]
    exact ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit.residue_distance_bilinear_form E.S _ _
  have height_bound_scaled_monomial : ∑ i ∈ Finset.range K.G.n, matrix_family_bilinear_form (f i) frame_residual ≤ matrix_family_bilinear_form (galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence) frame_residual :=
    ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.FieldVolume_1.pairing_le_sum_of_mem _ _ _
  have eq_zero_of_rat_mul_integral : galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) - E.sc.e * E.sc.T ^ 2 ≤ matrix_family_bilinear_form (f 0) frame_residual := by
    have h := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ hc1 nor_101 global_bound_of_local_estimates global_bound_of_local_estimates h_loc_19743 h_loc_10578
    have h_loc_6604 : f 0 = frame_residual := by simp only [hf, hy0, h_loc_1352]
    rw [h_loc_6604]
    linarith [(abs_le.1 h).1]
  have h_inj_122 : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (f (i + 1)) frame_residual := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ hc1 (K.inertia_action_of_finite_order _ (Nat.sub_le _ _)) global_bound_of_local_estimates (K.adm (i + 1) hi').2 h_loc_19743
      (com_125.Field.IntegralBasisPrimeParameters.uniform_basis_coordinates K.G hi'.le) h_loc_10578
  have hsum : galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (F r)) (E.exists_multiple_of_eigenvalue_mem (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, matrix_family_bilinear_form (f i) frame_residual := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have h_loc_5067 := h_inj_122
    rw [hn'] at h_loc_5067 ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at h_loc_5067
    have hs := Finset.sum_le_sum h_loc_5067
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [eq_zero_of_rat_mul_integral]
  set t := E.sc.T with ht
  have hlo_128 : (r : ℝ) ≤ t ^ 3 := h_linIndep_34.trans (pow_le_pow_left₀ (by linarith) h_le_4551 3)
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have h_le_3117 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have h_lt_1098 : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_le_4551 k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.hundred_le_thirtieth_power (le_self_pow₀ pol_110 (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul hlo_128 (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact h_lt_1098
  linarith [h_loc_10644, height_bound_scaled_monomial, hsum, h_le_3117]

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData

end
