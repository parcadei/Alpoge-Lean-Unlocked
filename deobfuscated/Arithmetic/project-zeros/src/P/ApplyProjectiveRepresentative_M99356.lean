module
public import P.RationalAdjointSpan_M30052
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace matrix_polynomial_condition
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem apply_projective_representative (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : lift_projective_values p y (exists_intermediate_field_with_indep_generators p t) = y t :=
  congrArg y (Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective t)
theorem sum_projective_representatives (g : OnePoint K → ℝ) : ∑ v ∈ prime_field_projective_points p K, g v = ∑ t, g (exists_intermediate_field_with_indep_generators p t) :=
  Finset.sum_map _ _ _
theorem sum_one_point (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem sum_const_projective_line (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_one_point, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem sum_except_fiber_add (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, sum_one_point (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem projective_lift_weight_eq_sum {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_bounded_integral_filtration (y t) R) (s : OnePoint K) :
    (filtered_interpolant (prime_field_projective_points p K) (lift_projective_values p y) R s).mul_volume_ball_le_lintegral_of_circle_average = ∑ t, (y t).mul_volume_ball_le_lintegral_of_circle_average := by
  delta filtered_interpolant
  rw [Data_1.projection_weight_eq_sum_1 _ (one_point_factor_ne_zero s)]
  delta projective_filtration_data
  rw [Fintype.sum_equiv (prime_field_projective_points p K).equivFin.symm _ (fun v => (filtration_eq_self_of_bounded R (lift_projective_values p y v.1)).mul_volume_ball_le_lintegral_of_circle_average)
      fun _ => rfl, Finset.sum_coe_sort (prime_field_projective_points p K) fun v => (filtration_eq_self_of_bounded R (lift_projective_values p y v)).mul_volume_ball_le_lintegral_of_circle_average, sum_projective_representatives]
  exact Finset.sum_congr rfl fun t _ => by rw [apply_projective_representative, (hy t).filtration_eq_self_of_bounded]
omit [Infinite K] in
theorem exceptional_fiber_degree_bound (b : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : CoreHypotheses M) (s : OnePoint K) :
    (b.matrix_action_value g hg c).mul_volume_ball_le_lintegral_of_circle_average = (b.exi_113 (field_range_le_of_ratios_generate s)).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.filtration_invariant_eq_integral, Mri_100.filtration_invariant_eq_integral]
  congr 1 with a
  delta FixedPairDecomposition.matrix_action_value FixedPairDecomposition.exi_113
  simp only [IsCompleteFiltration.step_eq_1, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ (one_point_factor_ne_zero s), SaturatedSiegelFamilyData.multiplier_eq_minor_criterion hg]
variable (P : GaloisEquivariantPlaneData p M)
theorem projection_weight_eq_base_add_sum (j : OnePoint (ZMod p)) : (P.projective_coordinate j).mul_volume_ball_le_lintegral_of_circle_average = P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average := by
  have hy (t : OnePoint (ZMod p)) : is_bounded_integral_filtration (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (projective_lift_weight_eq_sum hy OnePoint.infty).trans (sum_one_point _)
theorem affine_fiber_degree_sum (a b : ZMod p) :
    (P.residue_pair_value_1 a b).mul_volume_ball_le_lintegral_of_circle_average = (P.z OnePoint.infty b).mul_volume_ball_le_lintegral_of_circle_average + ∑ s : ZMod p, (P.z s (a + s * b)).mul_volume_ball_le_lintegral_of_circle_average := by
  have hy (t : OnePoint (ZMod p)) : is_bounded_integral_filtration (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (projective_lift_weight_eq_sum hy OnePoint.infty).trans (sum_one_point _)
theorem projection_weight_eq_sum (j : OnePoint (ZMod p)) : (P.H j).mul_volume_ball_le_lintegral_of_circle_average = P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average :=
  (exceptional_fiber_degree_bound _ _ _ OnePoint.infty).trans (projection_weight_eq_base_add_sum P j)
theorem projection_weight_expansion (hH : ∀ j, is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R)) :
    P.reindexed_weighted_element.mul_volume_ball_le_lintegral_of_circle_average = P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ j, ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average := by
  delta GaloisEquivariantPlaneData.reindexed_weighted_element
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, projective_lift_weight_eq_sum hH, P.c.adj_100.mul_volume_ball_le_lintegral_of_circle_average,
    Finset.sum_congr rfl fun j _ => projection_weight_eq_sum P j, Finset.sum_add_distrib, sum_const_projective_line, NNReal.coe_natCast]
  ring
theorem projection_weight_sum_bound : ∑ j, (P.projective_coordinate j).mul_volume_ball_le_lintegral_of_circle_average + ∑ a, ∑ b, (P.residue_pair_value_1 a b).mul_volume_ball_le_lintegral_of_circle_average =
    (p + 1) * (P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ j, ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average) := by
  rw [Finset.sum_congr rfl fun j _ => projection_weight_eq_base_add_sum P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => affine_fiber_degree_sum P a b,
    sum_except_fiber_add fun j a => (P.z j a).mul_volume_ball_le_lintegral_of_circle_average, Finset.sum_add_distrib, sum_const_projective_line]
  ring

end matrix_polynomial_condition
end Ari_102.PrimeLocalAnalysis
