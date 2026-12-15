module
public import P.BilinearFormFactor_M49649

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}
open int_102 int_102.Sub

private theorem zero_matrix_action_eq_first_coordinate (q : ℕ) (x : Fin (q + 1) → M.W) :
    arithmeticAction_1 M.W (exists_geometric_bound_of_generators K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [binary_map_apply_eq_sum, exists_geometric_bound_of_generators]
private theorem generator_series_eq_mul_trunc (q : ℕ) : exists_geometric_bound_of_generators K (q + 1) 0 = exists_geometric_bound_of_generators K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [exists_geometric_bound_of_generators, trunc, Matrix.mul_apply, eq_comm]

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem successor_measure_le (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrix_sequence_measure g (q + 1) X ≤
    Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X 0) + 𝔟.matrix_sequence_measure g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have exists_det_difference_representation : 𝔟.exists_glued_residue_data g (q + 1) ⊓ deriv_eq_sum_of_weighted_sum (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).exi_108 (exists_geometric_bound_of_generators K (q + 1) 0) =
      𝔟.exists_glued_residue_data g (q + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, zero_matrix_action_eq_first_coordinate, int_102.Sub.mem_bot_of_empty_variables, mem_coordinate_product_iff,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data g (q + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => Y i) = 𝔟.matrix_sequence_measure g q fun i => X (i + 1) :=
    (𝔟.matrix_measure_shift hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have is_unit_of_matrix_base_change : (𝔟.exists_glued_residue_data g (q + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (q + 1) => X i).map (exists_geometric_bound_of_generators K (q + 1) 0) ≤
      𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X 0 := by
    refine le_inf ((Sub.map_monomial_1 _ inf_le_left).trans_eq ?_) ?_
    · rw [generator_series_eq_mul_trunc, ← Sub.ring_map_comp_compatible, 𝔟.map_trunc_residue_data hg (by omega), 𝔟.matrix_coordinate_fiber_eq hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [zero_matrix_action_eq_first_coordinate]
      exact (mem_coordinate_product_iff _ x).1 hx.2 0
  rw [matrix_sequence_measure, Fin_101.weight_eq_map_add_inf_ker (exists_geometric_bound_of_generators K (q + 1) 0), exists_det_difference_representation, hY]
  gcongr
  exact Fin_101.subspace_measure_strict_mono.monotone is_unit_of_matrix_base_change

theorem finite_measure_le_sum (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrix_sequence_measure g q X ≤ ∑ i : Fin q, Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [matrix_sequence_measure_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.successor_measure_le hg q X).trans (by simpa using ih _)

theorem coordinate_pair_measure_eq : Fin_101.eta_100 (𝔟.exi_113 (matrix_coordinate_pair g)) = 𝔟.exi_111 := by
  refine 𝔟.fiber_rank_eq fun h => hg ?_
  simp_all [matrix_coordinate_pair, Matrix.det_fin_two]

theorem finite_measure_eq_sum (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrix_sequence_measure g q X = ∑ i : Fin q, Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.matrix_sequence_measure_zero]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.matrix_measure_shift hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, Fin_101.bottom_weight_eq_zero]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.matrix_sequence_measure_zero, 𝔟.coordinate_pair_measure_eq hg] using
        𝔟.sequence_measure_add_of_eventually_top hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem repeated_coordinate_measure_eq (z : M.F) (q : ℕ) : 𝔟.matrix_weight g z q ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z * q := by
  set S := 𝔟.exi_113 (matrix_coordinate_pair g)
  have hc (y : M.F) (a : ℝ) : (const S).matrix_scale_weight g q y a = ∑ i : Fin q, Fin_101.eta_100 (M := M) (S ⊓ y.step (a - i)) := by
    rw [matrix_scale_weight, matrix_sequence_measure, glue_const S hg, weighted_sum_inf, rank_direct_sum_eq_sum]
  have h0 (a : ℝ) : 𝔟.matrix_scale_weight g q 0 a = (const S).matrix_scale_weight g q 0 a := by
    rw [hc, matrix_scale_weight, 𝔟.finite_measure_eq_sum hg]
    intro i
    simp only [Mri_100.zero_step]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← bilinear_form_factor hg S, glued_residue_error, glued_residue_error]
  refine integral_mono (𝔟.integrable_scale_weight_sub g q z 0) ((const S).integrable_scale_weight_sub g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.finite_measure_le_sum hg q _

theorem depth_weight_le_pairing (z : M.F) : 𝔟.estimate_of_single_depth_weight g z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z :=
  le_of_tendsto (𝔟.tendsto_normalized_depth_weight hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.repeated_coordinate_measure_eq hg z q)⟩)

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
