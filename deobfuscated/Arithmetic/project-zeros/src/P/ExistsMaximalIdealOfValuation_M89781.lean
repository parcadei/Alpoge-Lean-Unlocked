module
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.Core_M77016
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

variable {A : DenseRationalPlaceSystem}

abbrev UniformBoxBounds (d : SubspaceDegree A) (C : ℝ) : Prop := d.UniformBoxBounds C

structure IsRat (d : SubspaceDegree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.type_a_weight_parity_condition y
  mean : y.mul_volume_ball_le_lintegral_of_circle_average = 0
  range : filtration_level_condition y R
  ht : d.D y ≤ B

theorem rational_place_system_dense (A : DenseRationalPlaceSystem) : A.toNormalizedMeasureAction.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toNormalizedMeasureAction.IsDense := rational_place_system_dense A

theorem paired_integrals_unit (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans A.mass

theorem map_to_residue_field_smul (P) (g : residue_coordinate_space) (y : A.M.F) : A.map_105 P (g • y) = g • A.map_105 P y :=
  DenseRationalPlaceSystem.residue_map_permute P g y

theorem residue_map_preserves_invariants (P) (y : A.M.F) : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ isi_100 (A.map_105 P y) = isi_100 y :=
  ⟨DenseRationalPlaceSystem.residue_map_preserves_invariants P y, DenseRationalPlaceSystem.integrality_test_map_residue P y⟩

theorem dist_map_to_residue_field_le (P) (y z : A.M.F) : dist (A.map_105 P y) (A.map_105 P z) ≤ dist y z := by
  simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul y z

theorem scale_radius_map_residue (P) {y : A.M.F} {δ R : ℝ} :
    (filtration_level_condition y R → filtration_level_condition (A.map_105 P y) R) ∧ (scale_radius_condition y δ R → scale_radius_condition (A.map_105 P y) δ R) :=
  scale_radius_pullback (A.red P) (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P)

theorem residue_map_valuation_matrix (P) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) :
    A.map_105 P (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) = witt_lift_matrix_condition (A.res P) Z :=
  DenseRationalPlaceSystem.residue_map_eval P (eventual_residue_model_of_local h)

theorem restrict_coordinate_element (P) (I : Finset prime_measure_index) : A.map_105 P (finite_coordinate_element A.toNormalizedMeasureAction I) = finite_coordinate_element (A.res P) I :=
  DenseRationalPlaceSystem.residue_map_eval P (eventual_residue_model_top I)

theorem exists_finite_variable_support {y : A.M.F} (h : A.type_a_weight_parity_condition y) : ∃ I, supported_on_variables I y := by
  obtain ⟨I, hI⟩ := h.polynomial_subalgebra_restriction
  refine ⟨I, fun g I' hg hd => Mri_100.ext (funext fun a => ?_)⟩
  exact int_102.Hom.maps_agree_on_generated_sublattice _ (ψ := int_102.Hom.analytic_at_matrix_of _)
    (fun U hU => action_fixes_configuration_subspace hg hd.symm hU) (hI I le_rfl a)

theorem mem_polar_cone_of_action_eq_zero {y : A.M.F} (h : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : mem_polar_cone_1 y := fun p hp => by
  have e := Mri_100.bilinear_form_centered (paired_integrals_unit A) y p
  rw [A.fixed_point_component_zero p hp, bilinear_form_zero_right, h, zero_mul] at e
  linarith

variable {d : SubspaceDegree A} {C : ℝ}
private theorem height_scalar_action (y : A.M.F) (c : ℝ) : d.D (y.represents_ultralimit_scalar_action c) = d.D y := by
  simpa using d.density_shift_smul 1 c y

private theorem abs_projection_le_dist (w y : A.M.F) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist w y := by
  have e := Mri_100.dist_sq_eq_base_add_coord_sq (paired_integrals_unit A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem exists_bounded_local_ideal_expansion (hA : UniformBoxBounds d C) : IsRat d 0 0 0 := by
  have e := Mri_100.residue_weight_eq_succ 0 (0 : A.M.F)
  rw [MetricCone.zero_smul'] at e
  refine ⟨DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.degree_zero_1.le⟩ <;>
    simp [Mri_100.zero_step, *]

theorem g (hA : UniformBoxBounds d C) (h : IsRat d y R B) (g : residue_coordinate_space) : IsRat d (g • y) R B :=
  ⟨h.fin.aeval_preserves_congruence g, (A.toNormalizedMeasureAction.projection_coloring_invariant g y).trans h.mean,
    (filtration_conditions_smul (δ := 0) g).1 h.range, (d.degree_invariant_of_weight_parity g h.fin).trans_le h.ht⟩

theorem smul (hA : UniformBoxBounds d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [Mri_100.residue_weight_eq_succ, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.density_shift_smul c 0 y).symm

theorem exists_maximal_ideal_of_valuation (hA : UniformBoxBounds d C) (h : A.type_a_weight_parity_condition y) (hR : filtration_level_condition y R) :
    IsRat d y.exists_maximal_ideal_of_valuation (R + |y.mul_volume_ball_le_lintegral_of_circle_average|) (d.D y) :=
  ⟨h.represents_ultralimit_scalar_action _, Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) y,
    by have e := hR.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average); rwa [abs_neg] at e, (height_scalar_action y _).le⟩

theorem prime_weight_bound_of_uniform_estimate (hA : UniformBoxBounds d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (a + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average|) B :=
  ⟨(h.fin.prime_weight_bound_of_uniform_estimate a).represents_ultralimit_scalar_action _, Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) _,
    by have e := (filtration_level_of_weight_bound a y).represents_ultralimit_scalar_action (-(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average); rwa [abs_neg] at e,
    (height_scalar_action _ _).trans_le ((d.level_bound_antitone h.fin a).trans h.ht)⟩

theorem modular_transition (hA : UniformBoxBounds d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.type_a_weight_parity_condition w ∧ scale_radius_condition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_agreeing_functional h.fin hδ
  have hm := paired_integrals_unit A
  have st : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := Mri_100.dist_scalar_action hm (y.modular_transition δ θ hδ) (-θ)
  have d₂ := Mri_100.dist_discretization_le (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have mab_100 := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.modular_transition θ hδ).represents_ultralimit_scalar_action _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (height_scalar_action _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (abs_projection_le_dist _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem box_bound_filtration_sum (hA : UniformBoxBounds d C) {z : A.M.F} (h : A.type_a_weight_parity_condition z) {ϑ : ℝ} (theta_pos_1 : 0 < ϑ) {r : ℕ}
    (hz : scale_radius_condition z ϑ (r * ϑ)) :
    (∀ a, A.type_a_weight_parity_condition (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (h.2 a), ?_⟩
  simp only [SubspaceDegree.residual_rank_eq_neg, Finset.sum_neg_distrib, mul_neg]
  rw [SubspaceDegree.D, (show scale_radius_condition_1 z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).integral_step_eq_sum_1 theta_pos_1 d.deg d.degree_bound_of_coordinates_mem
    d.degree_top_1 le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem exists_close_prime_approximation (hA : UniformBoxBounds d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.type_a_weight_parity_condition (y' ⊞₂ z') ∧
      filtration_level_condition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.map_105 P (y' ⊞₂ z')) (A.map_105 P y' ⊞₂ A.map_105 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.map_105 P y') (A.map_105 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', exists_map_of_commuting_action, my, derivation_y_eq, exists_gl_of_dyadic_inverse, -⟩ := hy.modular_transition hA hδ le_rfl
  obtain ⟨z', finite_of_separating_valuations, prime_ideal_matrix_lift, ReductionBounds, derivation_eq_on_transcendence_basis, -⟩ := hz.modular_transition hA hδ le_rfl
  have h_loc_672 : scale_radius_condition_1 y' δ S := ⟨my.1, my.2.mono hR⟩
  have bounded_coordinate_condition : scale_radius_condition_1 z' δ S := ⟨prime_ideal_matrix_lift.1, prime_ideal_matrix_lift.2.mono hR'⟩
  have hlo_118 := hy.range.nonneg_of_filtration_level (paired_integrals_unit A)
  have box := hA.box y' z' δ S hδ (by linarith) exists_map_of_commuting_action finite_of_separating_valuations h_loc_672 bounded_coordinate_condition
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have exh_100 := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y' z')
  have hT := fun T => (d.summable_log_prime_weights hδ exists_map_of_commuting_action finite_of_separating_valuations h_loc_672 bounded_coordinate_condition).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [SubspaceDegree.profile_distance] at box
  refine ⟨y', z', fun P => A.homogeneous_gradient_estimate P y' z', exists_gl_of_dyadic_inverse, derivation_eq_on_transcendence_basis, exists_map_of_commuting_action.box finite_of_separating_valuations, (my.2.box prime_ideal_matrix_lift.2).mono (by linarith),
    by linarith, fun P => DenseRationalPlaceSystem.scale_expression_nonneg P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.homogeneous_gradient_estimate _ y' z')]
    linarith [hT T, d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box finite_of_separating_valuations)]
  · obtain ⟨h₁, h₂⟩ := d.gradient_square_bound hδ exists_map_of_commuting_action finite_of_separating_valuations h_loc_672 bounded_coordinate_condition P
    refine ⟨h₁, ?_⟩
    rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue]
    linarith

end Ari_102.PrimeLocalAnalysis
