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

private theorem zero_matrix_action_eq_first_coordinate (q : ℕ) (x : Fin (q + 1) → M.W) : arithmeticAction_1 M.W (exists_geometric_bound_of_generators K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [binary_map_apply_eq_sum, exists_geometric_bound_of_generators]

private theorem generator_series_eq_mul_trunc (q : ℕ) : exists_geometric_bound_of_generators K (q + 1) 0 = exists_geometric_bound_of_generators K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, exists_geometric_bound_of_generators, trunc, eq_comm]

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem successor_measure_le (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrix_sequence_measure g (q + 1) X ≤
    Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X 0) + 𝔟.matrix_sequence_measure g q fun i => X (i + 1) := by
  have lead : (𝔟.exists_glued_residue_data g (q + 1)).map (exists_geometric_bound_of_generators K (q + 1) 0) = 𝔟.exi_113 (matrix_coordinate_pair g) := by
    rw [generator_series_eq_mul_trunc, ← Sub.ring_map_comp_compatible, 𝔟.map_trunc_residue_data hg (by omega), 𝔟.matrix_coordinate_fiber_eq hg]
  have com_108 := 𝔟.matrix_measure_shift hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at com_108
  rw [← com_108, matrix_sequence_measure, Fin_101.weight_eq_map_add_inf_ker (exists_geometric_bound_of_generators K (q + 1) 0), matrix_sequence_measure, inf_assoc]
  refine add_le_add (Fin_101.subspace_measure_strict_mono.monotone ((map_inf_le_1 _ _ _).trans (inf_le_inf lead.le ?_)))
    (Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_left _ fun x hx => (mem_coordinate_product_iff _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [zero_matrix_action_eq_first_coordinate]
    exact (mem_coordinate_product_iff _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (mem_coordinate_product_iff _ x).1 hx.1 i.succ) i
    exact zero_matrix_action_eq_first_coordinate q x ▸ hx.2

theorem finite_measure_le_sum (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrix_sequence_measure g q X ≤ ∑ i : Fin q, Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [matrix_sequence_measure_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.successor_measure_le hg q X).trans (add_le_add_right (ih _) _)

theorem coordinate_pair_measure_eq : Fin_101.eta_100 (𝔟.exi_113 (matrix_coordinate_pair g)) = 𝔟.exi_111 := by
  simpa [matrix_sequence_measure, product_top_eq_top, 𝔟.rank_glued_eq_mul hg] using (𝔟.congruence_measure_one hg fun _ => ⊤).symm

theorem finite_measure_eq_sum (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrix_sequence_measure g q X = ∑ i : Fin q, Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [matrix_sequence_measure_zero]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.matrix_measure_shift hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, Fin_101.bottom_weight_eq_zero]
    · simp [matrix_sequence_measure, h, product_top_eq_top, 𝔟.rank_glued_eq_mul hg, 𝔟.coordinate_pair_measure_eq hg]

theorem repeated_coordinate_measure_eq (z : M.F) (q : ℕ) : 𝔟.matrix_weight g z q ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z * q := by
  have const : ∀ (y : M.F) a, (SaturatedSiegelFamilyData.const (𝔟.exi_113 (matrix_coordinate_pair g))).matrix_scale_weight g q y a =
      ∑ i : Fin q, Fin_101.eta_100 (M := M) (𝔟.exi_113 (matrix_coordinate_pair g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [matrix_scale_weight, matrix_sequence_measure, glue_const _ hg, weighted_sum_inf, rank_direct_sum_eq_sum]
  rw [← bilinear_form_factor hg, glued_residue_error, glued_residue_error]
  refine integral_mono (integrable_scale_weight_sub _ g q z 0) (integrable_scale_weight_sub _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.finite_measure_le_sum hg q fun i => z.step (a - i))
    (𝔟.finite_measure_eq_sum hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => Mri_100.const_step_eq_top (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (Mri_100.const_step_eq_bot_of_lt h)

theorem depth_weight_le_pairing (z : M.F) : 𝔟.estimate_of_single_depth_weight g z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z := by
  refine le_of_tendsto (𝔟.tendsto_normalized_depth_weight hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.repeated_coordinate_measure_eq hg z q)

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
