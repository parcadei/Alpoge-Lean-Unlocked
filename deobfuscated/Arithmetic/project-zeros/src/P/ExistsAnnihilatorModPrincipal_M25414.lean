module

public import P.ResidueDerivationData_M44821
public import P.ContDiffClmApplyOfContDiff_M28386
public import P.ResidueComparisonOfBoundedSteps_M30520
public import P.FiltrationLevelOfWeightBound_M52372
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M75220

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {p : PadicComplexValuation L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ResidueDerivationData

theorem exists_annihilator_mod_principal (U : ResidueDerivationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ WeightReflectionOrbit h.toExt ℓ o → ∀ z w : h.W.M.F, projective_point_field_condition h.toExt ρ z →
      projective_point_field_condition h.toExt ρ w → quadruple_pair_condition h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → BoundedProductRing h.toExt ρ o' w →
        matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) ≤ matrix_family_bilinear_form (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) + γ + 3 * ρ * o' := by
  intro y u h_loc_99 z w hz hw hap o' ho' h_loc_21209
  have h_loc_2596 := h_loc_99
  obtain ⟨h_loc_1219, -, i, g, h_arg_10391, -⟩ := h_loc_2596
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_1219
  have hyg : dist y (g • (ℓ i).1) ≤ o := h_arg_10391
  have hθ : 0 < U.θ := U.theta_pos_3
  have hmM : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := U.s.differential_height_of_lattice_pairs.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral
  have hΛ : U.s.field_range_le_of_ratios_generate ∈ (PrimeIdealModel.rank_measure_tower_data (h.eval_sum_elim_eq_algebra_map_mul p)).reachable_vertex_lift (local_field_ball h.toExt U.r') U.s.field_range_le_of_ratios_generate 2 := by
    simp [MetricApproximationData.reachable_vertex_lift]
  have he : 0 ≤ U.e := by
    have := U.der_100.height_bound_of_local_bounds _ hΛ _ (U.mem i).1
    simpa only [MetricApproximationData.local_exponent_sum_sub_correction, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.der_100.uniform_variation_le _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (matrix_norm_nonneg _).trans (U.presentation_polynomials.1 _ (U.mem i).1).2
  have hκ := U.parameter_nonneg_4
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.prime_measure_estimate_pos
  have hpos : 0 < ρ + U.θ := by linarith
  have eva_108 : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have matrix_submodule_bound_combined : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have valuation_of_lie_reduction_1 : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have h_loc_102 : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : isi_100 y ≤ ρ + U.θ := by
    have h1 : isi_100 y ≤ dist y (g • (ℓ i).1) + isi_100 (g • (ℓ i).1) := by unfold isi_100; exact dist_triangle _ _ _
    have h2 : isi_100 (g • (ℓ i).1) = isi_100 (ℓ i).1 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions.invariant_smul (h := h.toExt) g _
    have h3 : isi_100 (ℓ i).1 ≤ dist (ℓ i).1 (U.galois_coordinate_eq i).1 + isi_100 (U.galois_coordinate_eq i).1 := by
      unfold isi_100; exact dist_triangle _ _ _
    have h4 := (U.mab_100 i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with h_arg_10601
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with h_arg_579
  have polynomial_criterion_of_level_bounds : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self eva_108]
  set y' : h.W.M.F := t • y with hy'
  have h_loc_7969 : y' ⊞₂ s • y = y := by rw [hy', smul_add_smul_same, polynomial_criterion_of_level_bounds, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := dist_add_right_1 y' (s • y)
    rw [h_loc_7969, gauss_valuation_smul] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * isi_100 y ≤ U.θ
    calc U.θ / (ρ + U.θ) * isi_100 y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have h_le_1447 : isi_100 y' ≤ ρ := by
    rw [hy', gauss_valuation_smul]
    show ρ / (ρ + U.θ) * isi_100 y ≤ ρ
    calc ρ / (ρ + U.θ) * isi_100 y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set exists_diagonalizing_matrix : h.W.M.F := w.prime_weight_bound_of_uniform_estimate A' with h_arg_138
  have hwb : Mri_100.BoundedFiltration exists_diagonalizing_matrix ρ := by have := Mri_100.bounded_filtration_truncate w A'; rwa [hA] at this
  obtain ⟨z', h_arg_5656, h_arg_13252⟩ := h_loc_21209
  have h_loc_24226 : dist w exists_diagonalizing_matrix ≤ o' := (dist_approximation_le_1 A' w z' (by rwa [hA])).trans h_arg_13252
  have h_le_2665 : isi_100 exists_diagonalizing_matrix ≤ ρ := hwb.exists_uniform_weight_power_bound (by linarith) hmM.le
  have h_loc_21451 : (y ⊞₂ z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := by rw [Mri_100.filtration_sum_projection, hy0, hz.1, zero_add]
  have h_loc_19367 := GaloisMeasure_10.residue_comparison_of_bounded_steps U.s.differential_height_of_lattice_pairs (x := y ⊞₂ z) (z := z) (w := exists_diagonalizing_matrix) (by linarith) hwb h_loc_21451 hc0
    (fun a => by
      have e : exists_diagonalizing_matrix.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (GaloisMeasure_10.con_101 U hρ (le_of_eq (by rw [hc, hB])) y u h_loc_99 z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have h_loc_19069 : ∀ x, isi_100 (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error x) = isi_100 x := fun x => (U.s.differential_height_of_lattice_pairs.res.residue_map_preserves_invariants x).2
  have h_le_1298 : ∀ x x', dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error x) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error x') ≤ dist x x' :=
    fun x x' => U.s.differential_height_of_lattice_pairs.res.dist_residue_map_le_1 x x'
  have exists_normalized_moment_derivative : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)) ≤ U.θ := by
    refine (h_le_1298 _ _).trans ((dist_translate_scaled_sum _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have h_loc_4118 : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) ≤ o' := (h_le_1298 _ _).trans h_loc_24226
  have h_loc_11504 : isi_100 (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : isi_100 (y' ⊞₂ z) ≤ isi_100 y' + isi_100 z := by
      have := dist_translate_scaled_sum y' z 0 0
      rwa [box_zero_eq_top] at this
    linarith [hz.2]
  have l1 := com_125.pairing_sub_le_dist_mul_norm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w)
  have exists_square_decomposition_of_quartic := com_125.pairing_sub_le_dist_mul_norm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z))
  have exi_119 := com_125.pairing_sub_le_dist_mul_norm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix)
  have count_le_succ_height_mul_pi := com_125.pairing_sub_le_dist_mul_norm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z)
  rw [h_loc_19069] at l1 exists_square_decomposition_of_quartic exi_119 count_le_succ_height_mul_pi
  rw [matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)),
    matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z))] at exists_square_decomposition_of_quartic
  rw [matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z), matrix_family_pairing_comm (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error z)] at count_le_succ_height_mul_pi
  have p1 : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)) * isi_100 w ≤ U.θ * ρ :=
    mul_le_mul exists_normalized_moment_derivative hw.2 (matrix_norm_nonneg _) hθ.le
  have p2 : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) * isi_100 (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul h_loc_4118 h_loc_11504 (matrix_norm_nonneg _) ho'
  have projection_eq_of_bracket_eq_zero : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y' ⊞₂ z)) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error (y ⊞₂ z)) * isi_100 exists_diagonalizing_matrix ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul exists_normalized_moment_derivative h_le_2665 (matrix_norm_nonneg _) hθ.le
  have closed_pair_orbit_bound : dist (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error exists_diagonalizing_matrix) (U.s.differential_height_of_lattice_pairs.dist_le_of_rare_residue_error w) * isi_100 z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul h_loc_4118 hz.2 (matrix_norm_nonneg _) ho'
  have h_lt_3 : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, h_lt_3]
  linarith only [l1, exists_square_decomposition_of_quartic, exi_119, count_le_succ_height_mul_pi, p1, p2, projection_eq_of_bracket_eq_zero, closed_pair_orbit_bound, h_loc_19367, hγ']

end ResidueDerivationData

end ExtendedRiemannHypothesis_1.Sub_100
