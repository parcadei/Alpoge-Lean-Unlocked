module

public import P.SmulEqLeftMulMatrix_M44585
import P.IntegrableMulOnFundamentalInterval_M68411
import P.DistDiscretizationLe_M06609
import P.IsClosedSubmoduleLe_M72803

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem add_eq_witt_sum (x y : Mri_100 L) : x ⊞₂ y = pol_100 x y := by
  have left : dist x (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) ≤ 1 / 2 * dist x y := (IntegralBounds_1.dist_midpoint_left_1 x y).le
  have right : dist (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, filtration_sum_comm, IntegralBounds_1.dist_midpoint_left_1, dist_comm]; linarith
  rw [box, Had_100.mid, ← Had_100.eq_segment_point_of_dist_le (by norm_num) left right, ← smul_eq_left_mul_matrix, ← mul_smul]
  norm_num
theorem sum_step_eq_finset_sup (x y : Mri_100 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [add_eq_witt_sum, sum_split_function]
theorem independent_sum_matrix_estimate (x y : Mri_100 L) : matrix_family_bilinear_form x y = ∫ p, p.1 * p.2 ∂theta_add_two_smul x y := by
  rw [matrix_family_bilinear_form, isi_100, isi_100, zero_eq_mk_zero, IntegralBounds_1.dist_zero_sq_eq_pairing, IntegralBounds_1.dist_zero_sq_eq_pairing, IntegralBounds_1.pairing_sub_self, ← filtration_pairing]
  ring
theorem theta_level_add_eq_map (x y : Mri_100 L) : (x ⊞₂ y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [add_eq_witt_sum, quadratic_error_bound_3]
theorem filtration_degree_supermodular (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : Mri_100 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (x ⊞₂ y) := by
  rw [add_eq_witt_sum]
  exact filtration_estimate_of_finite_range deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem lipschitz_scaled_projection (A : ℝ≥0) : LipschitzWith 1 (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) := IntegralBounds_1.lipschitz_scaled_projection A
theorem dist_truncate_sq (A : ℝ≥0) (x : Mri_100 L) : dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.exists_computable_theta_level :=
  IntegralBounds_1.dist_truncate_sq A x
theorem dist_discretization_le {δ θ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) : dist x (x.modular_transition δ θ hδ) ≤ δ * √(paired_integrals_eq_diagonal L) :=
  IntegralBounds_1.dist_discretization_le hδ x
theorem supermodular_degree_filtration_comparison (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Mri_100 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [add_eq_witt_sum]
  exact ⟨filtration_estimate_of_finite_range deg P h0 sup hx hy hx' hy', sum_step_mem hx hx' hy'⟩
theorem box_mono_2 {x x' y y' : Mri_100 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [add_eq_witt_sum, add_eq_witt_sum]; exact IntegralBounds_1.filtration_sum_mono h h'
theorem sum_distribution_eq_map_add (x y : Mri_100 L) : theta_add_two_smul x (x ⊞₂ y) = (theta_add_two_smul x y).map fun p => (p.1, p.1 + p.2) := by
  rw [add_eq_witt_sum, filtration_measure_sum]
theorem add_const_eq_scalar_action (x : Mri_100 L) (c : ℝ) : x ⊞₂ const c = x.represents_ultralimit_scalar_action c := by rw [add_eq_witt_sum, IntegralBounds_1.filtration_sum_const_eq_translate]
theorem scalar_action_add_left (x y : Mri_100 L) (c : ℝ) : x.represents_ultralimit_scalar_action c ⊞₂ y = (x ⊞₂ y).represents_ultralimit_scalar_action c := by
  rw [add_eq_witt_sum, add_eq_witt_sum, IntegralBounds_1.filtration_sum_smul_left]
theorem comp_add_distrib (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (x : Mri_100 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [add_eq_witt_sum, IntegralBounds_1.filtration_sum_comp_eq_comp_add]
theorem comp_add_action (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (V x : Mri_100 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [add_eq_witt_sum, add_eq_witt_sum, add_eq_witt_sum, IntegralBounds_1.filtration_sum_comp_assoc]
theorem comp_id_1 (h : ThresholdIndexedPath id) (x : Mri_100 L) : comp id h x = x := IntegralBounds_1.comp_id_1 h x
theorem smul_eq_comp (t : ℝ≥0) (h : ThresholdIndexedPath fun a => t * a) (x : Mri_100 L) : t • x = comp _ h x := IntegralBounds_1.weighted_scale_eq_comp t h x
theorem prime_weight_eq_comp (A : ℝ≥0) (h : ThresholdIndexedPath fun a => max (-A) (min A a)) (x : Mri_100 L) : prime_weight_bound_of_uniform_estimate A x = comp _ h x :=
  IntegralBounds_1.prime_weight_eq_comp A h x
theorem dist_comp_sq_eq_integral (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x : Mri_100 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.exists_computable_theta_level := IntegralBounds_1.dist_comp_sq_eq_integral φ ψ hφ hψ x
theorem lipschitz_with_comp {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Mri_100 L → Mri_100 L) := IntegralBounds_1.lipschitz_with_comp h hK
theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun A : ℝ≥0 => prime_weight_bound_of_uniform_estimate A x) atTop (𝓝 x) := IntegralBounds_1.tendsto_filtration_approx x
theorem dist_le_of_mutual_shift {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.represents_ultralimit_scalar_action δ) (h₂ : y ≤ x.represents_ultralimit_scalar_action δ) :
    dist x y ≤ δ * √(paired_integrals_eq_diagonal L) := IntegralBounds_1.dist_le_of_mutual_shift hδ h₁ h₂
theorem is_closed_submodule_le : IsClosed {p : Mri_100 L × Mri_100 L | p.1 ≤ p.2} := IntegralBounds_1.is_closed_submodule_le
theorem is_closed_step_membership {S : Set L} (hS : Con_101.is_algebraic_of_mem_adjoin_1 S ⊆ S) : IsClosed {x : Mri_100 L | ∀ a, x.step a ∈ S} :=
  IntegralBounds_1.is_closed_step_membership hS
end Mri_100

end Ari_102
