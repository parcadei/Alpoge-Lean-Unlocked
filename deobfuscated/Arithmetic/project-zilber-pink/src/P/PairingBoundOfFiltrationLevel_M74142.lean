module
public import P.TendstoSingleDepthWeight_M75561
public import P.TendstoNormalizedDepthWeight_M17947

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem h_arg_9408.local_test_le_bilinear_form_sub {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (p p' y y' : X) :
    matrix_family_bilinear_form y y' - √(dist p p' ^ 2 + isi_100 y ^ 2 - 2 * (matrix_family_bilinear_form p' y - matrix_family_bilinear_form p y)) * isi_100 y' ≤ matrix_family_bilinear_form p' y' - matrix_family_bilinear_form p y' := by
  have nonproportional_of_distinct_unit_residues : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + isi_100 y ^ 2 - 2 * (matrix_family_bilinear_form p' y - matrix_family_bilinear_form p y) := by
    rw [dist_sq_eq_symm_integral, norm_add_sq_1, dist_sq_eq_symm_integral p p', matrix_family_pairing_comm (p ⊞₂ y) p', matrix_family_pairing_comm p p']; linarith [pairing_box_add_of_opposite p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le nonproportional_of_distinct_unit_residues) (matrix_norm_nonneg y')
  linarith [pairing_box_add_of_opposite y' p y, pairing_sub_le_dist_mul_norm y' (p ⊞₂ y) p', matrix_family_pairing_comm y y', matrix_family_pairing_comm p y', matrix_family_pairing_comm p' y']

namespace FixedPairDecomposition
variable (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def pairing_bound_of_filtration_level (z z' : M.F) (q : ℕ) : ℝ := matrix_family_bilinear_form (subspace_complexity_filtration z' q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q)

theorem tendsto_filtration_difference_quotient (z z' : M.F) :
    Tendsto (fun q : ℕ => c.pairing_bound_of_filtration_level hg z z' q / q) atTop (𝓝 (c.estimate_of_single_depth_weight g z' - c.estimate_of_single_depth_weight g z)) := by
  refine ((c.tendsto_single_depth_weight hg z').sub (c.tendsto_single_depth_weight hg z)).congr fun q => by
    rw [pairing_bound_of_filtration_level, ← sub_div]; ring_nf
end FixedPairDecomposition

theorem h_arg_9408.le_of_normalized_limits {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (wed_100 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu wed_100 fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem h_arg_9408.tendsto_neg_slope (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem h_arg_9408.sqrt_mul_pair_eq_cast_mul (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end weighted_atlas_transform
end Ari_102
