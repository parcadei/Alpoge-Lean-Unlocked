import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace prime_reduction_compatibility
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [Fintype Γ]

theorem equivariant_of_eq {x y : (characteristic_locus → Γ) → W.M.F} (h : ∀ E, siegel_uniformization_1 E → x E = y E) (hy : EquivariantFiltrationAssignment y) : EquivariantFiltrationAssignment x where
  eqv g E hE := by rw [h E hE, h _ (hE.prime_power_lift_condition_reindex g), hy.eqv g E hE]
  preserved_under_nonneg_shift E hE := h E hE ▸ hy.preserved_under_nonneg_shift E hE

theorem le_congr_on_uniformizations_1 [AddCommGroup Γ] {x y z : (characteristic_locus → Γ) → W.M.F} (h : ∀ E, siegel_uniformization_1 E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show siegel_uniformization_1 fun ω => E ω + E' ω from (hE.siegel_uniformization_add_right_function id).exists_level_three_translate), h E hE.exists_level_three_translate, hy E E' hE]

theorem equivariant_filtration_smul_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  preserved_under_nonneg_shift E hE := (hx.preserved_under_nonneg_shift E hE).smul c

theorem pre_one {j : ℕ} (x : ReductionCompatible W j) : pre 1 x = reduction_compatible_succ x :=
  funext fun L => by simp only [pre, reduction_compatible_succ, one_smul]

theorem pre_smul_eq_smul_succ {j : ℕ} (c : ℝ≥0) (x : ReductionCompatible W j) : pre c (fun E => c • x E) = fun E => c • reduction_compatible_succ x E :=
  funext fun L => by simp only [pre, reduction_compatible_succ, MetricCone.smul_metric_cone_box]

theorem compare_succ_succ {D : CommonMeasureFamily W} {η l : ℝ} (L : FiltrationBreakpoints D η l) (i j : ℕ) :
    compare_local_measure_profiles L (i + 1) (j + 1) = reduction_compatible_succ (compare_local_measure_profiles L i j) := by
  simp only [compare_local_measure_profiles]

theorem galois_estimate_of_dense_family [NeZero p] [W.IsDense] (h_loc_3425 : modular_prime_condition_7) {D : CommonMeasureFamily W} {η l : ℝ} (to_homogeneous_elimination_data : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (L : FiltrationBreakpoints D η l) : ∀ i j, EquivariantFiltrationAssignment (compare_local_measure_profiles L i j) ∧ Le (compare_local_measure_profiles L i j) (witt_lift_matrix_condition W)
  | 0, j => ⟨(L.good j).equivariant_filtration_assignment_of_approx, (L.good j).indicator_transform_le_smul to_homogeneous_elimination_data⟩
  | i + 1, 0 => ⟨(L.good 0).equivariant_filtration_assignment_of_approx, (L.good 0).indicator_transform_le_smul to_homogeneous_elimination_data⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := galois_estimate_of_dense_family h_loc_3425 to_homogeneous_elimination_data L i j
    have h := h_loc_3425 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one, one_smul] at h
    rw [compare_succ_succ]
    exact ⟨h.1, h.2.1⟩

end prime_reduction_compatibility

open prime_reduction_compatibility in
theorem prime_reduction_of_residue (h_arg_7878 : prime_reduction_bound) (h_loc_3425 : modular_prime_condition_7)
    (h_arg_7883 : prime_residue_condition_64) (h_arg_4073 : modular_residue_condition) : prime_reduction_compatibility := by
  intro p _ _ W _ n i j l ρ t J η D L hN to_homogeneous_elimination_data hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_arg_7878 L hN to_homogeneous_elimination_data hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (nonnegative_scale_3 η l) q, h_arg_7883 hN.place_mul_norm_pow_le_one hN.sum hq, ?_⟩
    have eq := h_arg_4073 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.equivariant_filtration_assignment_of_approx.2.2
    have hu := galois_estimate_of_dense_family h_loc_3425 to_homogeneous_elimination_data L i (j + 1)
    have h := h_loc_3425 hm (relation_coordinate_estimate (hq.equivariant_filtration_assignment_of_approx.2.2.eqv.smul ρ) l)
    refine ⟨equivariant_of_eq eq h.1, le_congr_on_uniformizations_1 eq ?_⟩
    have := h.2.2 _ (equivariant_filtration_smul_1 hu.1 l) hle
    rwa [pre_smul_eq_smul_succ] at this

end w_arith.E.PrimePowerResidues
