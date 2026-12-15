module

public import P.ExistsResidueSpecialization_M80458
public import P.CardResidueFamilyBound_M41504
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.AdelicMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_finset_sum_le_sum_dist_2 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem exists_uniform_affine_relation_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → galois_weight_type L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i))
      (X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → (∀ i, E.EncodingSizeBounds m (a i) (q' i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, E.RelativeDifferentialPointData m r (q' i)) → E.coordinate_extension_condition X → E.coordinate_extension_condition X' →
      (∀ i, thi_100 (fun o => E.exists_residue_specialization r (X i) o ≠ E.exists_residue_specialization r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := card_residue_family_bound (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν h_loc_15316 h_loc_4263 h_mem_1440 h_le_8100 h_loc_18761 blo_104 hJ' hpr
  have h_lt_305 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have h1 := hc₀ E hE m a q X hν h_loc_15316 blo_104
  have h2 := hc₀ E hE m a q' X' hν h_loc_4263 hJ'
  have hU : ∀ i, siegel_uniformization_1 (X i) := ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).mp blo_104).1
  have hU' : ∀ i, siegel_uniformization_1 (X' i) := ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X')).mp hJ').1
  have hmid : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q i) (X i))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (dist_finset_sum_le_sum_dist_2 _ _ _).trans ?_
    calc ∑ i, dist (E.commute_or_bounded_common_multiple (a i) (q i) (X i)) (E.commute_or_bounded_common_multiple (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            h_mem_1440 i (q i) (q' i) (X i) (X' i) (h_le_8100 i) (h_loc_18761 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have exc_101 : 0 ≤ t := by positivity
  have valuation_condition_of_analytic_hypotheses : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have h_le_515 : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos h_lt_305 κ)).mpr hν
  have h_loc_15713 : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [h_le_515, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.number_field_measure_eq]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [valuation_condition_of_analytic_hypotheses]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 exc_101
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q' X'))
      ≤ dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q X)) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q i) (X i)) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q i) (X i))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q' i) (X' i)) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.commute_or_bounded_common_multiple (a i) (q' i) (X' i)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans h_loc_15713
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end ExtendedRiemannHypothesis_1.AdelicMeasure

end
