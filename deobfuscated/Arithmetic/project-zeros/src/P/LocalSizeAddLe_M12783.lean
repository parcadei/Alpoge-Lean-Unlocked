module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.BilinearFormLowerBound_M42036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem local_size_add_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h1 := MetricCone.norm_add_sq_1 x y
  have h2 := (abs_le.mp (MetricCone.abs_bilinear_form_le_1 x y)).2
  have hx := MetricCone.matrix_norm_nonneg x
  have hy := MetricCone.matrix_norm_nonneg y
  have hxy := MetricCone.matrix_norm_nonneg (x ⊞₂ y)
  nlinarith

theorem size_sum_le_sum_size {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ν : Type} [Fintype ν]
    (u : ν → X) : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ u) ≤ ∑ i, isi_100 (u i) := by
  classical
  have key : ∀ l : List ν, isi_100 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => isi_100 (u i)).sum := by
    intro l
    induction l with
    | nil => simp [MetricCone.prime_local_map_zero]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (local_size_add_le _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold prime_power_fiber_scaling_finset_sum
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem sq_common_multiple_le_pairing_add : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m a q → siegel_uniformization_1 X →
      isi_100 (E.commute_or_bounded_common_multiple a q X) ^ 2 ≤ galois_weight_pairing_2 m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hF.1, hF.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.nat_matrix_to_real := hE.1
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) (by omega) global_bound_of_local_estimates global_bound_of_local_estimates hF.2.2.2.2 hX
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  have h_loc_10644 : isi_100 (E.commute_or_bounded_common_multiple a q X) = isi_100 (E.ℛ.pow_100 a q X) := by
    show isi_100 (E.S.res.map_105 _) = _
    unfold com_125.Field.GradedCoefficientSystem.map_105
    exact (Mri_100.pairing_le_and_norm_eq _ _ _ _ 0).2
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have h_loc_4200 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h_loc_4200 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have adj_101 : E.sc.T ≠ 0 := h_loc_18580.ne'
          field_simp
  rw [h_loc_10644]
  linarith

theorem encoding_size_bounds_family : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (sequence_index_bound : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (∀ i, E.EncodingSizeBounds m (b i) (q i)) → E.coordinate_extension_condition sequence_index_bound →
      isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ sequence_index_bound hF hX
  have hU : ∀ i, siegel_uniformization_1 (sequence_index_bound i) := (Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence.mp hX).1
  have h_diff : 0 ≤ E.Z := by linarith [E.number_field_measure_eq]
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right h_diff pol_110
  have hi : ∀ i, isi_100 (E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) h_diff two_ne_zero).mp
      (hc E hE m (q i) (b i) (sequence_index_bound i) (hF i) (hU i))) hZT
  have h_loc_10644 : isi_100 (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q sequence_index_bound)) = isi_100 (E.residue_family_element b q sequence_index_bound) := by
    show isi_100 (E.S.res.map_105 _) = _
    unfold com_125.Field.GradedCoefficientSystem.map_105
    exact (Mri_100.pairing_le_and_norm_eq _ _ _ _ 0).2
  rw [h_loc_10644]
  calc isi_100 (E.residue_family_element b q sequence_index_bound) ≤ ∑ i, isi_100 (E.ℛ.pow_100 (b i) (q i) (sequence_index_bound i)) := size_sum_le_sum_size _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
