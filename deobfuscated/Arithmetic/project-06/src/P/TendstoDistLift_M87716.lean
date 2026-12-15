module

public import P.AevalPreservesCongruence_M20071
import P.EventuallyOneLeScale_M11041
import P.PairingSingletonEqIntegral_M11882

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeMetricCones
open RealScaleEstimates

variable {R : UltrafilterScale} {S : ResidueDerivationData R} {T : ℕ → ScaleStepHypotheses S.A}

private theorem tendsto_dist_lift (p q : FermionicVacuumRelations S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (pointed_metric_ultralimit.mk p) (pointed_metric_ultralimit.mk q))) :=
  (pointed_metric_ultralimit.tendsto_dist_lift p q).congr fun i => abs_inv_mul_eq_div S i _

private theorem exists_uniform_derivation (x : S.X) : ∃ y : nonnegative_real_parameter S, S.SubmoduleLimitModel y.val x.1 ∧ x.1 = pointed_metric_ultralimit.mk y := by
  obtain ⟨adm, b, e⟩ := S.rep_limit_model x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem exists_ultralimit_action_representatives (g : ProjectiveVarieties_1) (x : S.X) :
    ∃ y y' : nonnegative_real_parameter S, x.1 = pointed_metric_ultralimit.mk y ∧ (g • x).1 = pointed_metric_ultralimit.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := exists_uniform_derivation x
  obtain ⟨-, b, e'⟩ := (rep.aeval_preserves_congruence g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_scaled_cone_pairing {x z : S.root_coroot_span} {y y'} (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => MetricCone.matrix_family_bilinear_form (y i).exists_maximal_ideal_of_valuation (y' i).exists_maximal_ideal_of_valuation / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.matrix_family_bilinear_form x z)) := by
  have lim := (h.tendsto_bilinear_form_1 h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [Mri_100.bilinear_form_centered (pairing_singleton_eq_integral S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).EquivariantRadialContraction)
include H

private theorem encode_integral_pair_smul (g : ProjectiveVarieties_1) (x : S.X) : encode_integral_pair H (g • x).1 = g • encode_integral_pair H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := exists_ultralimit_action_representatives g x
  rw [e, e', ultralimit_map_mk_1, ultralimit_map_mk_1, ultralimit_mk_action]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.map_smul_1 _ _))

private theorem dist_encode_zero_eq_norm (x : S.X) : dist (encode_integral_pair H x.1) (encode_integral_pair H 0) = MetricCone.isi_100 x.1 := by
  obtain ⟨y, rep, e⟩ := exists_uniform_derivation x
  refine tendsto_nhds_unique ?_ rep.tendsto_scaled_values_of_submodule_limit.2.1
  rw [e, ultralimit_map_mk_1, metric_ultralimit_representative_identity]
  exact (tendsto_dist_lift _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.dist_origin _))

private theorem two_point_test_measure_condition (x : S.root_coroot_span) : Had_100.real_function_measure_condition (two_point_test_value x : TwoPointTestFunction S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 q
  obtain ⟨m, hm⟩ := pointed_metric_ultralimit.product_geodesic_apply p q ht
  rw [pointed_metric_ultralimit.geodesic_mk_eq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_rescaled_pairing H y p).const_mul _).add ((tendsto_rescaled_pairing H y q).const_mul _))
    (tendsto_rescaled_pairing H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.busemann_function_condition _ _ _ t ht) (sq_nonneg _)

private theorem two_point_test_value_zero (x : S.root_coroot_span) : two_point_test_value x (encode_integral_pair H 0) = 0 := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [metric_ultralimit_representative_identity]
  refine tendsto_nhds_unique (tendsto_rescaled_pairing H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [FermionicVacuumRelations.exists_valuation_adapted_coordinates, hi.busemann_basepoint_eq_zero, zero_div]

private theorem two_point_test_value_smul (t : ℝ≥0) (x : S.root_coroot_span) (p : TwoPointTestFunction S T) : two_point_test_value (t • x) p = t * two_point_test_value x p := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [pointed_metric_ultralimit.ultralimit_mk_action]
  refine tendsto_nhds_unique (tendsto_rescaled_pairing H _ p) (((tendsto_rescaled_pairing H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [pointed_metric_ultralimit.scale_bounded_sequence, hi.bound_smul, mul_div_assoc]

private theorem two_point_test_value_smul_1 (g : ProjectiveVarieties_1) (x : S.X) (p : TwoPointTestFunction S T) : two_point_test_value (g • x).1 (g • p) = two_point_test_value x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := exists_ultralimit_action_representatives g x
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [e, e', ultralimit_mk_action]
  refine tendsto_nhds_unique (tendsto_rescaled_pairing H _ _) ((tendsto_rescaled_pairing H y p).congr' (H.mono fun i hi => ?_))
  simp only [FermionicVacuumRelations.aeval_preserves_congruence, hy, hi.pairing_smul_invariant]

private theorem two_point_difference_le_dist_product (x z : S.root_coroot_span) (p q : TwoPointTestFunction S T) :
    (two_point_test_value x p - two_point_test_value z p) - (two_point_test_value x q - two_point_test_value z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨y', rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 q
  refine le_of_tendsto_of_tendsto (((tendsto_rescaled_pairing H y p).sub (tendsto_rescaled_pairing H y' p)).sub
    ((tendsto_rescaled_pairing H y q).sub (tendsto_rescaled_pairing H y' q))) ((pointed_metric_ultralimit.tendsto_dist_lift y y').mul (tendsto_dist_lift p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, abs_inv_mul_eq_div, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.abs_sub_le_mul_dist _ _ _ _) (sq_nonneg _)

private theorem bilinear_le_filtration_entry (x z : S.X) : MetricCone.matrix_family_bilinear_form x.1 z.1 ≤ two_point_test_value x.1 (encode_integral_pair H z.1) := by
  obtain ⟨y, rep, e⟩ := exists_uniform_derivation x
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, e'⟩ := exists_uniform_derivation z
  refine le_of_tendsto_of_tendsto (tendsto_scaled_cone_pairing rep sum_coeff_smul_monomial_eq_aeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', ultralimit_map_mk_1]
    exact tendsto_rescaled_pairing H y (vacuum_relations_of_parameter H y')
  · exact div_le_div_of_nonneg_right (hi.pairing_le_busemann _ _) (sq_nonneg _)

private theorem two_point_distance_formula (x : S.root_coroot_span) (p : TwoPointTestFunction S T) :
    dist p (encode_integral_pair H x) ^ 2 ≤ dist p (encode_integral_pair H 0) ^ 2 + MetricCone.isi_100 x ^ 2 - 2 * two_point_test_value x p := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [ultralimit_map_mk_1, metric_ultralimit_representative_identity]
  refine le_of_tendsto_of_tendsto ((tendsto_dist_lift p _).pow 2) ((((tendsto_dist_lift p FermionicVacuumRelations.exists_valuation_adapted_coordinates).pow 2).add
    ((pointed_metric_ultralimit.tendsto_scaled_values_of_submodule_limit y).pow 2)).sub ((tendsto_rescaled_pairing H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [abs_inv_mul_eq_div, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.dist_sq_le _ _) (sq_nonneg _)

theorem equivariant_radial_contraction : (hadamard_action H).EquivariantRadialContraction where
  map_smul_1 := encode_integral_pair_smul H
  dist_map_le_1 x y := ((exists_nonexpansive_test_function H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  dist_origin := dist_encode_zero_eq_norm H
  busemann_function_condition x := two_point_test_measure_condition H x.1
  busemann_basepoint_eq_zero x := two_point_test_value_zero H x.1
  bound_smul t x := two_point_test_value_smul H t x.1
  pairing_smul_invariant := two_point_test_value_smul_1 H
  abs_sub_le_mul_dist x y := two_point_difference_le_dist_product H x.1 y.1
  pairing_le_busemann := bilinear_le_filtration_entry H
  dist_sq_le x := two_point_distance_formula H x.1

end Ari_102.number_field_zeta_condition.PrimeMetricCones
