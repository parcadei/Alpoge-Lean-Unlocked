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
  rw [T.matrix_family_identity, neg_neg, CommensurableSublatticeFamily.rel_eq_of_real]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (Con_101.strict.monotone inf_le_left))).symm

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q) (hf : EquivariantRadialContraction Q f) (hp : configuration_measure_condition_2 Q f) {x x' : configuration_space N} {I
    : Finset N}
include hf hp

theorem configuration_relation_eq_scale_threshold (hx : Q x) (hx' : Q x') (h : configuration_space.agree_on_finset I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x'))).toReal = scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ := by
  rw [R.theta_trace_to_real_eq_sub hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem galois_family_estimate (hx : Q x) (hx' : Q x') (h : configuration_space.agree_on_finset I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = configuration_space.configuration_dist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), scale_threshold_1 1 r) := by
  have d0 : 0 ≤ configuration_space.configuration_dist I x x' := Real.sqrt_nonneg _
  have hd : configuration_space.configuration_dist I x' x = configuration_space.configuration_dist I x x' := by
    unfold configuration_space.configuration_dist; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have exists_monic_annihilator_of_commute : ∀ r, n.exists_monic_annihilator_of_commute n' r + n'.exists_monic_annihilator_of_commute n r = 2 * scale_threshold_1 (configuration_space.configuration_dist I x x') r := fun r => by
    rw [R.T.relation_to_real_eq, R.T.relation_to_real_eq, e, e', R.configuration_relation_eq_scale_threshold hf hp hx hx' h, R.configuration_relation_eq_scale_threshold hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.exists_monic_annihilator_of_commute n' r + n'.exists_monic_annihilator_of_commute n r)) = _
  simp_rw [exists_monic_annihilator_of_commute]
  rw [MeasureTheory.integral_const_mul, integral_scale_threshold d0]
  congr 1
  ring

include hQ
theorem real_measure_eq_scale_threshold (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.exists_uniform_valuation_bound_of_is_algebraic c (R.U x)) (R.T.exists_uniform_valuation_bound_of_is_algebraic φ R.T.o)).toReal = scale_threshold_1 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.exists_uniform_valuation_bound_of_is_algebraic φ R.T.o = R.T.exists_uniform_valuation_bound_of_is_algebraic c (R.T.exists_uniform_valuation_bound_of_is_algebraic (-(c - φ)) (R.U configuration_space.exists_bounded_local_ideal_expansion)) := by
    rw [← Closed_1.matrix_pow_prod_add_single _ _ o, R.U_zero]; congr 1; ring
  rw [e, Closed_1.rel_transform_eq _ (R.mem x hx) (R.T.iterate_mem_ratio_closure _ _ o), R.configuration_relation_eq_scale_threshold hf hp hx hQ.zero
      hI.filtration_agrees_on_finset,
    hI.configuration_dist_zero]

private theorem iterate_subset_eq_scaled_coordinates (hx : Q x) {ξ coordinate_values : ℝ} (h₀ : 0 < coordinate_values) (le : coordinate_values ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.eval_weighted_homogeneous_scale ξ)) (e' : n'.pt.1 = R.U (x.eval_weighted_homogeneous_scale coordinate_values)) : n' = exists_iterate_stable_prime_subset ProjectiveKobayashiChain.o n (coordinate_values / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (ProjectiveKobayashiChain.o : R.T.X).pt.1 = R.U configuration_space.exists_bounded_local_ideal_expansion := (int_102.Sub.pow_unit_1 _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.eval_weighted_homogeneous_scale y) →
      dist ProjectiveKobayashiChain.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), scale_threshold_1 1
          r) := fun hy em => by
    rw [dist_comm, R.galois_family_estimate hf hp (hQ.scale hx hy) hQ.zero (hI.eval_weighted_homogeneous_scale hy).filtration_agrees_on_finset em o,
      (hI.eval_weighted_homogeneous_scale hy).configuration_dist_zero, (hQ.plus hx).norm_scale_1 hy]
  refine Had_100.eq_segment_point_of_dist_le ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.galois_family_estimate hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.weighted_evaluation_set_inclusion h₀ hξ) e' e,
      hI.dist_scaled_eq_abs_sub_mul_norm h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem scaled_evaluation_subobject (hx : Q x) {ξ coordinate_values : ℝ} (h₀ : 0 < coordinate_values) (le : coordinate_values ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.exists_uniform_valuation_bound_of_is_algebraic (ξ * β) (R.U (x.eval_weighted_homogeneous_scale ξ)) ≤ R.T.exists_uniform_valuation_bound_of_is_algebraic (coordinate_values * β) (R.U (x.eval_weighted_homogeneous_scale coordinate_values)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.exists_configuration_point_lift hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (ProjectiveKobayashiChain.shifted_lattice_interpolation ProjectiveKobayashiChain.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.iterate_subset_eq_scaled_coordinates hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((ShiftedValuedLattice.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.exists_uniform_valuation_bound_of_is_algebraic (-a) A :=
    fun a A => by rw [R.T.matrix_family_identity, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (ProjectiveKobayashiChain.o : R.T.X).pt.1 = R.T.o from int_102.Sub.pow_unit_1 _,
    show coordinate_values / ξ * (ξ * β) = coordinate_values * β by field_simp,
    show -(-(1 - coordinate_values / ξ) * (ξ * β)) = (ξ - coordinate_values) * β by field_simp] at key
  have o' := R.T.iterate_mem_ratio_closure (-(coordinate_values * β)) _ o
  have h_loc_8064 := R.T.iterate_mem_ratio_closure ((ξ - coordinate_values) * β) _ mU
  have := (Closed_1.transform_le_transform_iff (coordinate_values * β) ((R.T.C Unit).inf_mem o' h_loc_8064) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [Closed_1.shift_inf _ o' h_loc_8064, ← Closed_1.matrix_pow_prod_add_single _ _ o, ← Closed_1.matrix_pow_prod_add_single _ _ mU, add_neg_cancel,
      Closed_1.zero_stage_eq_self o,
    show coordinate_values * β + (ξ - coordinate_values) * β = ξ * β by ring] at this

theorem scaled_measure_eq_threshold_difference (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.exists_monic_annihilator_of_commute (R.T.o ⊓ R.T.exists_uniform_valuation_bound_of_is_algebraic c (R.U x)) φ = scale_threshold_1 x.norm (c - φ) - scale_threshold_1 x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.real_measure_eq_scale_threshold hQ hf hp hx c 0
  rw [Closed_1.zero_stage_eq_self o, sub_zero] at h0
  rw [← int_102.Sub.pow_unit_1 R.T.o, Closed_1.relative_weight_eq_difference (R.T.iterate_mem_ratio_closure _ _ (R.mem x hx)) hφ, int_102.Sub.pow_unit_1,
    R.real_measure_eq_scale_threshold hQ hf hp hx, h0]
end ClosedConfigurationModel

end Ari_102
