module

public import P.FunctionalSubLeOfReplacement_M70853
import P.IntegrableMulOnFundamentalInterval_M82066
import P.PlaneInterpolationBound_M69555

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open Had_100

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {f : prime_measure_space_type N}

theorem Closed_1.relation_to_real_eq (T : Closed_1) (F G : T.X) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute F G r = (T.rel F.pt.1 (T.exists_uniform_valuation_bound_of_is_algebraic (-r) G.pt.1)).toReal := by
  rw [Closed_1.rel_to_real_eq_sub F.pt.2 (Closed_1.transform_mem_of_mem _ G.pt.2), ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, Con_101.rel_eq_val_sup_sub, T.matrix_family_identity, neg_neg]
  rfl

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f) {x x' : configuration_space N} {I : Finset N}
include hf hp

theorem configuration_relation_eq_scale_threshold (hx : Q x) (hx' : Q x') (h : configuration_space.agree_on_finset I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x'))).toReal = scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ := by
  rw [R.theta_trace_to_real_eq_sub hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem galois_family_estimate (hx : Q x) (hx' : Q x') (h : configuration_space.agree_on_finset I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = configuration_space.configuration_dist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), scale_threshold_1 1 r) := by
  have comm : configuration_space.configuration_dist I x' x = configuration_space.configuration_dist I x x' := by simp only [configuration_space.configuration_dist, sub_sq_comm]
  have hd : 0 ≤ configuration_space.configuration_dist I x x' := Real.sqrt_nonneg _
  simp only [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Closed_1.relation_to_real_eq, e, e', R.configuration_relation_eq_scale_threshold hf hp hx hx' h, R.configuration_relation_eq_scale_threshold hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_scale_threshold hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem real_measure_eq_scale_threshold (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.exists_uniform_valuation_bound_of_is_algebraic c (R.U x)) (R.T.exists_uniform_valuation_bound_of_is_algebraic φ R.T.o)).toReal = scale_threshold_1 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.configuration_dist_zero, ← R.configuration_relation_eq_scale_threshold hf hp hx hQ.zero hI.filtration_agrees_on_finset,
    ← Closed_1.rel_transform_eq c (R.mem x hx) (R.T.iterate_mem_ratio_closure _ _ ho), ← Closed_1.matrix_pow_prod_add_single _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem iterate_subset_eq_scaled_coordinates (hx : Q x) {ξ coordinate_values : ℝ} (h₀ : 0 < coordinate_values) (le : coordinate_values ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.eval_weighted_homogeneous_scale ξ)) (e' : n'.pt.1 = R.U (x.eval_weighted_homogeneous_scale coordinate_values)) : n' = exists_iterate_stable_prime_subset ProjectiveKobayashiChain.o n (coordinate_values / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have sum_range_double_even_odd : (ProjectiveKobayashiChain.o : R.T.X).pt.1 = R.U configuration_space.exists_bounded_local_ideal_expansion := (int_102.Sub.pow_unit_1 _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.eval_weighted_homogeneous_scale η)),
      dist ProjectiveKobayashiChain.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), scale_threshold_1 1 r) := fun hη _ em => by
    rw [dist_comm, R.galois_family_estimate hf hp (hQ.scale hx hη) hQ.zero (hI.eval_weighted_homogeneous_scale hη).filtration_agrees_on_finset em sum_range_double_even_odd,
      (hI.eval_weighted_homogeneous_scale hη).configuration_dist_zero, (hQ.plus hx).norm_scale_1 hη]
  refine eq_segment_point_of_dist_le ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.galois_family_estimate hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.weighted_evaluation_set_inclusion h₀ hξ) e' e, hI.dist_scaled_eq_abs_sub_mul_norm h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem scaled_evaluation_subobject (hx : Q x) {ξ coordinate_values : ℝ} (h₀ : 0 < coordinate_values) (le : coordinate_values ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.exists_uniform_valuation_bound_of_is_algebraic (ξ * β) (R.U (x.eval_weighted_homogeneous_scale ξ)) ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic (coordinate_values * β) (R.U (x.eval_weighted_homogeneous_scale coordinate_values)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.exists_configuration_point_lift hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (ProjectiveKobayashiChain.shifted_lattice_interpolation ProjectiveKobayashiChain.o n (τ := coordinate_values / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.iterate_subset_eq_scaled_coordinates hQ hf hp hx h₀ le e e'] at term
  have exists_uniform_model_threshold := (ShiftedValuedLattice.shift (-(coordinate_values * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftedValuedLattice.shift_add, ← ShiftedValuedLattice.shift_add,
    show -(coordinate_values * β) + coordinate_values / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(coordinate_values * β) + -(1 - coordinate_values / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ShiftedValuedLattice.shift_zero_eq_value] at exists_uniform_model_threshold
  rw [← e, ← e', R.T.matrix_family_identity, R.T.matrix_family_identity, ← int_102.Sub.pow_unit_1 R.T.o]
  exact exists_uniform_model_threshold

theorem scaled_measure_eq_threshold_difference (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.exists_monic_annihilator_of_commute (R.T.o ⊓ R.T.exists_uniform_valuation_bound_of_is_algebraic c (R.U x)) φ = scale_threshold_1 x.norm (c - φ) - scale_threshold_1 x.norm c := by
  have e := Closed_1.relative_weight_eq_difference (R.T.iterate_mem_ratio_closure c _ (R.mem x hx)) hφ
  have e₀ := R.real_measure_eq_scale_threshold hQ hf hp hx c 0
  rw [Closed_1.zero_stage_eq_self (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [int_102.Sub.pow_unit_1, R.real_measure_eq_scale_threshold hQ hf hp hx, e₀] at e
end ClosedConfigurationModel

end Ari_102
