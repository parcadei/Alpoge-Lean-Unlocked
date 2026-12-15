module
public import P.ConfigurationMapNormalization_M98452
public import P.BoundedFamilyPrimeEstimate_M28448

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalEquivariantData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem dist_le_of_near_nonneg_pairing {X : Type*} [MetricSpace X] [MetricCone X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ matrix_family_bilinear_form z z') (hN : isi_100 y ≤ N) (hN' : isi_100 y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : isi_100 z ≤ N + e := by
    have := dist_triangle z y 0
    have h_loc_8439 : isi_100 z = dist z 0 := rfl
    have hy0 : isi_100 y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : isi_100 z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have h_loc_8439 : isi_100 z' = dist z' 0 := rfl
    have hy0 : isi_100 y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have h_loc_20426 : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral]
    have a1 := pow_le_pow_left₀ (matrix_norm_nonneg z) hz 2
    have a2 := pow_le_pow_left₀ (matrix_norm_nonneg z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem coordinate_extension_estimate {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : galois_weight_type L} (hc : 1 ≤ c)
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (ha' : SublatticeShiftAndTailConditions w sc c B m' a') (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m' q')
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    sc.ω.hol_101 (1 / 5) fun P => dist (w.dist_le_of_rare_residue_error P (R.pow_100 a q X)) (w.dist_le_of_rare_residue_error P (R.pow_100 a' q' X')) ≤
      2 * sc.e + √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + (isi_100 (R.pow_100 a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨-, -, hn'⟩ := ArithmeticVolume_6.configuration_map_normalization ha'
  obtain ⟨-, -, g, -, -, h_mem_1067⟩ := id ha
  obtain ⟨-, -, g', -, -, h_loc_24644⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  obtain ⟨-, -, hM2⟩ := ArithmeticVolume_6.depth_approximation_condition R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.hol_101 (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.tau_pos
    linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.hol_101.eve_100 _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨h_loc_3705, h_le_3344⟩
  obtain ⟨E, hE⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha hq hX P hP
  obtain ⟨E', hle_121⟩ := ArithmeticVolume_6.residue_value_ne_base hc ha' hq' hX' P hP
  have hc1 := h_loc_3705 E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have nor_101 := h_le_3344 E' ⟨hle_121.1, fun α τ' => (hle_121.2 α τ').trans hτ⟩
  have hip := NumberFieldReductionBounds.bounded_family_prime_estimate w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (h_mem_1067 i.2).1) (fun i => (h_loc_24644 i.2).1) hE hle_121
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  exact dist_le_of_near_nonneg_pairing hc1 nor_101 hip (le_of_eq (w.projection_preserves_coordinate_and_size hSp _).2) (le_of_eq (w.projection_preserves_coordinate_and_size hSp _).2)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.LocalEquivariantData
