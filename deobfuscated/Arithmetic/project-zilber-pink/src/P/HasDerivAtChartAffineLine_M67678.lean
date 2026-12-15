import P.CoordinatePairWeight_M72494
import P.WeightedProductBound_M11445

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeCongruence

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

abbrev has_100 : PrimeLocalAnalysis.scalar_extension_condition_1 p Ω :=
  linear_relation_space p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)

theorem affine_line_eq_zero_one (s : OnePoint (padic_matrix_set_transform p)) : (has_100 X).exi_113 s = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 s := finite_fiber_map_eq_modification p _ _ s

private theorem card_projective_residue_finset : (projective_residue_finset p).card = 3 := by
  classical
  simp [projective_residue_finset]

private theorem marked_fiber_sum_eq (f : OnePoint (padic_matrix_set_transform p) → ℝ) :
    ∑ v ∈ projective_residue_finset p, f v = f ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) + f ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) + f ∞ := by
  classical
  simp [projective_residue_finset, Finset.sum_insert, add_assoc]

theorem finite_fiber_of_affine_derivative (t : padic_matrix_set_transform p) (exc_101 : t ≠ 0) (mem_base_of_mem_dvr_localizations : t ≠ 1) :
    isi_100 (has_100 X) ^ 2 ≤ (has_100 X).estimate_of_single_depth_weight (t : padic_matrix_set_transform p) ((has_100 X).exi_113 (t : padic_matrix_set_transform p)) := by
  have hs : ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ∉ projective_residue_finset p := by simp [projective_residue_finset, exc_101, mem_base_of_mem_dvr_localizations]
  have := single_depth_scaled_estimate p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145) (by rw [card_projective_residue_finset]; norm_num)
    hs 1 (by rw [card_projective_residue_finset]; norm_num) one_ne_zero (has_100 X)
  rw [pairing_self_eq_norm_sq, NNReal.coe_one, div_one, inv_one, one_smul, ← finite_fiber_map_eq_modification] at this
  exact this


private theorem padic_depth_difference :
    (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up + (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
        (PrimeResidueMatrices.projective_residue_value X 0 1 1) + (has_100 X).estimate_of_single_depth_weight ∞ (X.padic_value_prime_zpow 0).exi_145 - (has_100 X).coefficient_bound_of_algebraic_independence = isi_100 (has_100 X) ^ 2 := by
  have H := (transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).eq
  rw [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, marked_fiber_sum_eq, PrimeResidueMatrices.interpolant_zero, PrimeResidueMatrices.interpolant_one, PrimeResidueMatrices.interpolant_infty] at H
  exact H

private theorem projective_weight_at_one :
    (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (PrimeResidueMatrices.projective_residue_value X 0 1 1) ≤ isi_100 (has_100 X) ^ 2 := by
  have h := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (PrimeResidueMatrices.projective_residue_value X 0 1 1)
  have fib : (has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = PrimeResidueMatrices.projective_residue_value X 0 1 1 := by
    rw [affine_line_eq_zero_one]; exact PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one
  have n := weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 (has_100 X) ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
  rw [fib] at h n
  rwa [pairing_self_eq_norm_sq, n] at h

theorem projective_pairing_of_sum (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ) : (has_100 X).coefficient_bound_of_algebraic_independence ≤ κ := by
  have e := padic_depth_difference X
  have h0 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up
  have hinf := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ∞ (X.padic_value_prime_zpow 0).exi_145
  rw [affine_line_eq_zero_one] at h0 hinf
  linarith [projective_weight_at_one X]

theorem generic_pair_gap_bound (hgen : ∃ a b : padic_matrix_set_transform p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ isi_100 (has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p)) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (b : padic_matrix_set_transform p))) :
    κ ≤ (has_100 X).coefficient_bound_of_algebraic_independence := by
  obtain ⟨a, b, hab, ha0, harnack_imaginary_part, analytic_polynomial_condition_of_special_linear, hb1, hk⟩ := hgen
  have fin : (has_100 X).transcendental_parameter_condition :=
    (transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).fin
  rw [← affine_line_eq_zero_one, ← affine_line_eq_zero_one] at hk
  have first_factor_relation_of_product := marked_fiber_dichotomy_of_val_le_two p (a := ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (b := ((b : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)))
    (by simpa using hab) ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ((has_100 X).exi_113 (b : padic_matrix_set_transform p)) fin
  have coeff_add_2 := finite_fiber_of_affine_derivative X a ha0 harnack_imaginary_part
  have valuation_det_le_of_span := finite_fiber_of_affine_derivative X b analytic_polynomial_condition_of_special_linear hb1
  have box := weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate (has_100 X) ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) 0
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p))
  rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero, zero_add, binary_sum_comm 0, box_zero_eq_top] at box
  have h_loc_21356 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((a : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p))
  have self := ContinuousWeights.pairing_add_self ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ((has_100 X).exi_113 (b : padic_matrix_set_transform p))
  have mem_succ_of_bounded_iteration : isi_100 ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) = isi_100 (has_100 X) := weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 _ _
  have c1 := matrix_family_pairing_comm (has_100 X) (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p)
    ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p)))
  have c2 := matrix_family_pairing_comm ((has_100 X).exi_113 (a : padic_matrix_set_transform p) ⊞₂ (has_100 X).exi_113 (b : padic_matrix_set_transform p)) ((has_100 X).exi_113 (a : padic_matrix_set_transform p))
  have h_loc_13910 : isi_100 ((has_100 X).exi_113 (a : padic_matrix_set_transform p)) ^ 2 = isi_100 (has_100 X) ^ 2 := by rw [mem_succ_of_bounded_iteration]
  linarith

theorem affine_line_power_bound (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ) (con_105 : κ ≤ (has_100 X).coefficient_bound_of_algebraic_independence) :
    isi_100 (has_100 X) ^ 2 ≤
      (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
  have e := padic_depth_difference X
  have h0 := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) (X.padic_value_prime_zpow 0).up
  have hinf := weighted_atlas_transform.TranscendentalParameter.depth_weight_le_pairing (has_100 X) ∞ (X.padic_value_prime_zpow 0).exi_145
  rw [affine_line_eq_zero_one] at h0 hinf
  rw [affine_line_eq_zero_one, PrimeResidueMatrices.comap_one_eq_residue X zero_ne_one]
  linarith

open Classical in
private def flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem one_point_coe_one_sub (t : padic_matrix_set_transform p) : (flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p)) • ((t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
    ((1 - t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [flat_condition_transpose, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem padic_action_fixes_infinity : (flat_condition_transpose : GL (Fin 2) (padic_matrix_set_transform p)) • (∞ : OnePoint (padic_matrix_set_transform p)) = ∞ := by
  simp [flat_condition_transpose, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem infinity_fixed_weight_estimate
    (hinf : X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) :
    (has_100 X).exists_polynomial_mobius_transform flat_condition_transpose =
      (has_100 X).hom (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit) := by
  refine weighted_atlas_transform.TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, padic_action_fixes_infinity, weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, affine_line_eq_zero_one]; exact hinf.symm
  | coe t =>
    rw [weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, one_point_coe_one_sub, weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, affine_line_eq_zero_one, affine_line_eq_zero_one]
    exact (PrimeResidueMatrices.fiber_action_one_sub X zero_ne_one t).symm

open Classical in
private theorem infinity_fixed_pairing_estimate
    (hinf : X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) :
    (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) =
      (has_100 X).estimate_of_single_depth_weight ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
  have e := infinity_fixed_weight_estimate X hinf
  have pair_eq_code_of_equality : (flat_condition_transpose (p := p)) • ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    rw [one_point_coe_one_sub, sub_zero]
  have ms := (weighted_atlas_transform.TranscendentalParameter.depth_weight_transform (has_100 X) (has_100 X) ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
    ((has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) (flat_condition_transpose (p := p))).2.2
  have fib : (has_100 X).exi_113 ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) =
      Fin_101.map_mem_cone_of_maps_generators (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)
        ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) := by
    rw [← weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, ← e, weighted_atlas_transform.TranscendentalParameter.finite_fiber_matrix_action, pair_eq_code_of_equality]
  rw [pair_eq_code_of_equality, e] at ms
  have key : weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))
      (Fin_101.map_mem_cone_of_maps_generators (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)
        ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))))
      ((has_100 X).hom (X.act.hom (PrimeResidueMatrices.modular_fiber_index p m 0 1)) (X.act.eta_100 (PrimeResidueMatrices.modular_fiber_index p m 0 1) Unit)) =
      (has_100 X).estimate_of_single_depth_weight ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) ((has_100 X).exi_113 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) :=
    weighted_atlas_transform.TranscendentalParameter.depth_weight_map _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem coordinate_chart_inf : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem shifted_chart_inf : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊓ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : weighted_polynomial_submodule_of_lattice_pairs p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem shifted_chart_sup : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊔ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1)) =
    map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ⊔ map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + lie_preservation_equations 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem infinity_chart_decomposition
    (hinf : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0))) :
    X.a (PrimeResidueMatrices.modular_fiber_index p m 0 1) • PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ := by
  have fg := fun v : weighted_polynomial_submodule_of_lattice_pairs p m => (Or.inl (Submodule.fg_span_singleton v) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le v))
  rw [hinf, lattice_automorphism_subgroup.smul_metric_cone_box, X.smul_zeta_eq _ (fg _), X.smul_zeta_eq _ (fg _), linearized_chart_equivariant, linearized_chart_equivariant, map_smul,
    PrimeResidueMatrices.fiber_map_first_basis zero_ne_one, PrimeResidueMatrices.fiber_map_second_basis zero_ne_one]
  have neg : map_aeval_eq_zero_of_ker_le (-lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.exists_bihomogeneous_coordinates.mod _ _ (fg _) (fg _), X.exists_bihomogeneous_coordinates.mod _ _ (fg _) (fg _), coordinate_chart_inf, shifted_chart_inf, shifted_chart_sup]

theorem residue_chart_at_infinity
    (hinf : PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞ = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0)))
    (hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : padic_matrix_set_transform p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ isi_100 (has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p)) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (b : padic_matrix_set_transform p))) :
    (has_100 X).transcendental_parameter_condition ∧ (has_100 X).coefficient_bound_of_algebraic_independence ≤ κ ∧
      ∀ t : padic_matrix_set_transform p, isi_100 (has_100 X) ^ 2 ≤ (has_100 X).estimate_of_single_depth_weight (t : padic_matrix_set_transform p) ((has_100 X).exi_113 (t : padic_matrix_set_transform p)) := by
  have con_105 := generic_pair_gap_bound X hgen
  refine ⟨(transcendental_submodule_condition p (projective_residue_finset p) (theta_triple_profile (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.projective_residue_value X 0 1 1) (X.padic_value_prime_zpow 0).exi_145)).fin,
    projective_pairing_of_sum X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [infinity_fixed_pairing_estimate X (infinity_chart_decomposition X hinf)]
    exact affine_line_power_bound X hsum con_105
  by_cases h1 : t = 1
  · subst h1
    exact affine_line_power_bound X hsum con_105
  exact finite_fiber_of_affine_derivative X t h0 h1

end Omega
end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeCongruence
