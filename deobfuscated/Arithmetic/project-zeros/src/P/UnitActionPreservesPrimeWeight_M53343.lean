module
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
public import P.SubmodulePreorder_M44948

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem local_approximation_truncate {D : ℕ} {c : ℝ} {y : M.F} (h : N.local_approximation_bound p D c y) (A : ℝ≥0) :
    N.local_approximation_bound p D (max c 0) (y.prime_weight_bound_of_uniform_estimate A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (int_102.Sub.transform_submodule_bot _).le.trans bot_le
    | (exfalso; linarith)

theorem unit_action_preserves_prime_weight (u : (Moc_101 M)ˣ) (A : ℝ≥0) (y : M.F) :
    unit_action_hom u • y.prime_weight_bound_of_uniform_estimate A = (unit_action_hom u • y).prime_weight_bound_of_uniform_estimate A := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [lattice_automorphism_subgroup.smul_step_bounds, Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step, lattice_automorphism_subgroup.smul_step_bounds]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem truncated_filtration_comparison {L : Type} [CompleteValuedLattice L] {x y : Mri_100 L} {c : ℝ} (hc : 0 ≤ c) (h : SquareCornerBounds x y c)
    (A : ℝ≥0) : SquareCornerBounds (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) c := by
  have key : ∀ {z w : Mri_100 L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.prime_weight_bound_of_uniform_estimate A).step a ≤ (w.prime_weight_bound_of_uniform_estimate A).step (a - c) := by
    intro z w hzw a
    rw [Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalPrimeMeasure_2
