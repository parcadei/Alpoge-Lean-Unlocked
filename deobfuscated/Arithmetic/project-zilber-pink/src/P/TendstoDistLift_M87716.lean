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

private theorem weighted_square_le_product {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [abs_inv_mul_eq_div, abs_inv_mul_eq_div]; ring

private theorem exists_valuation_relation_1 {x : S.root_coroot_span} {y : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) :
    ∃ c : nonnegative_real_parameter S, (∀ i, c.val i = (y i).exists_maximal_ideal_of_valuation) ∧ pointed_metric_ultralimit.mk c = x := by
  have e := h.tendsto_scaled_values_of_submodule_limit.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).exists_maximal_ideal_of_valuation, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, pointed_metric_ultralimit.scheme_with_ideal_mk_congr.2 (e.congr fun i => ?_)⟩
  · have d := Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral S.A) (y i) 0
    rwa [Mri_100.valuation_zero_2] at d
  · rw [abs_inv_mul_eq_div, dist_comm]

private theorem tendsto_scaled_cone_pairing {x z : S.root_coroot_span} {y y'} (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => MetricCone.matrix_family_bilinear_form (y i).exists_maximal_ideal_of_valuation (y' i).exists_maximal_ideal_of_valuation / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.matrix_family_bilinear_form x z)) := by
  obtain ⟨c, hc, rfl⟩ := exists_valuation_relation_1 h
  obtain ⟨c', hc', rfl⟩ := exists_valuation_relation_1 h'
  refine (pointed_metric_ultralimit.tendsto_bilinear_form_1 c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).EquivariantRadialContraction)
include H

private theorem encode_integral_pair_smul (g : ProjectiveVarieties_1) (x : S.X) : encode_integral_pair H (g • x).1 = g • encode_integral_pair H x.1 := by
  obtain ⟨-, b, e⟩ := S.rep_limit_model x
  obtain ⟨-, b', e'⟩ := ((S.rep_limit_model x).aeval_preserves_congruence g).1
  change encode_integral_pair H (S.projective_action g x.1) = _
  rw [e', e, ultralimit_map_mk_1, ultralimit_map_mk_1, ultralimit_mk_action]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (H.mono fun i hi => hi.map_smul_1 (g i) _)

private theorem dist_encode_zero_eq_norm (x : S.X) : dist (encode_integral_pair H x.1) (encode_integral_pair H 0) = MetricCone.isi_100 x.1 := by
  have h := S.rep_limit_model x
  have lim := h.tendsto_scaled_values_of_submodule_limit.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [ultralimit_map_mk_1, metric_ultralimit_representative_identity]
  refine tendsto_nhds_unique (pointed_metric_ultralimit.tendsto_dist_lift _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [vacuum_relations_of_parameter, FermionicVacuumRelations.exists_valuation_adapted_coordinates]
  rw [abs_inv_mul_eq_div, hi.dist_origin]

private theorem two_point_test_measure_condition (x : S.root_coroot_span) : Had_100.real_function_measure_condition (two_point_test_value x : TwoPointTestFunction S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 q
  obtain ⟨z, hz⟩ := pointed_metric_ultralimit.product_geodesic_apply p q ht
  rw [pointed_metric_ultralimit.geodesic_mk_eq p q z ht hz]
  refine le_of_tendsto_of_tendsto (((tendsto_rescaled_pairing H y p).const_mul _).add ((tendsto_rescaled_pairing H y q).const_mul _))
    (tendsto_rescaled_pairing H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.busemann_function_condition _ _ _ t ht) (sq_nonneg _)

private theorem two_point_test_value_zero (x : S.root_coroot_span) : two_point_test_value x (encode_integral_pair H 0) = 0 := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [metric_ultralimit_representative_identity]
  exact tendsto_nhds_unique (tendsto_rescaled_pairing H y FermionicVacuumRelations.exists_valuation_adapted_coordinates)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [FermionicVacuumRelations.exists_valuation_adapted_coordinates, hi.busemann_basepoint_eq_zero]))

private theorem two_point_test_value_smul (t : ℝ≥0) (x : S.root_coroot_span) (p : TwoPointTestFunction S T) : two_point_test_value (t • x) p = t * two_point_test_value x p := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [pointed_metric_ultralimit.ultralimit_mk_action]
  refine tendsto_nhds_unique (tendsto_rescaled_pairing H _ q)
    (((tendsto_rescaled_pairing H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [pointed_metric_ultralimit.scale_bounded_sequence, hi.bound_smul, mul_div_assoc]

private theorem two_point_test_value_smul_1 (g : ProjectiveVarieties_1) (x : S.X) (p : TwoPointTestFunction S T) : two_point_test_value (g • x).1 (g • p) = two_point_test_value x.1 p := by
  obtain ⟨-, b, e⟩ := S.rep_limit_model x
  obtain ⟨-, b', e'⟩ := ((S.rep_limit_model x).aeval_preserves_congruence g).1
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  change two_point_test_value (S.projective_action g x.1) _ = _
  rw [e', e, ultralimit_mk_action]
  exact tendsto_nhds_unique (tendsto_rescaled_pairing H _ _)
    ((tendsto_rescaled_pairing H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.pairing_smul_invariant (g i) _ _).symm))

private theorem two_point_difference_le_dist_product (x z : S.root_coroot_span) (p q : TwoPointTestFunction S T) :
    (two_point_test_value x p - two_point_test_value z p) - (two_point_test_value x q - two_point_test_value z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨y', rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 q
  refine le_of_tendsto_of_tendsto
    (((tendsto_rescaled_pairing H y p).sub (tendsto_rescaled_pairing H y' p)).sub ((tendsto_rescaled_pairing H y q).sub (tendsto_rescaled_pairing H y' q)))
    ((pointed_metric_ultralimit.tendsto_dist_lift y y').mul (pointed_metric_ultralimit.tendsto_dist_lift p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact weighted_square_le_product i (hi.abs_sub_le_mul_dist _ _ _ _)

private theorem bilinear_le_filtration_entry (x z : S.X) : MetricCone.matrix_family_bilinear_form x.1 z.1 ≤ two_point_test_value x.1 (encode_integral_pair H z.1) := by
  have hx := S.rep_limit_model x
  have hz := S.rep_limit_model z
  have lim := tendsto_scaled_cone_pairing hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [ultralimit_map_mk_1]
  exact le_of_tendsto_of_tendsto lim (tendsto_rescaled_pairing H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.pairing_le_busemann _ _) (sq_nonneg _))

private theorem two_point_distance_formula (x : S.root_coroot_span) (p : TwoPointTestFunction S T) :
    dist p (encode_integral_pair H x) ^ 2 ≤ dist p (encode_integral_pair H 0) ^ 2 + MetricCone.isi_100 x ^ 2 - 2 * two_point_test_value x p := by
  obtain ⟨y, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 p
  rw [ultralimit_map_mk_1, metric_ultralimit_representative_identity]
  refine le_of_tendsto_of_tendsto ((pointed_metric_ultralimit.tendsto_dist_lift q (vacuum_relations_of_parameter H y)).pow 2)
    ((((pointed_metric_ultralimit.tendsto_dist_lift q FermionicVacuumRelations.exists_valuation_adapted_coordinates).pow 2).add ((pointed_metric_ultralimit.tendsto_scaled_values_of_submodule_limit y).pow 2)).sub
      ((tendsto_rescaled_pairing H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.dist_sq_le (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [abs_inv_mul_eq_div]; ring
  simp only [vacuum_relations_of_parameter, FermionicVacuumRelations.exists_valuation_adapted_coordinates, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem equivariant_radial_contraction : (hadamard_action H).EquivariantRadialContraction where
  map_smul_1 g x := encode_integral_pair_smul H g x
  dist_map_le_1 x z := by
    have h := (exists_nonexpansive_test_function H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  dist_origin x := dist_encode_zero_eq_norm H x
  busemann_function_condition x := two_point_test_measure_condition H x.1
  busemann_basepoint_eq_zero x := two_point_test_value_zero H x.1
  bound_smul t x p := two_point_test_value_smul H t x.1 p
  pairing_smul_invariant g x p := two_point_test_value_smul_1 H g x p
  abs_sub_le_mul_dist x z p q := two_point_difference_le_dist_product H x.1 z.1 p q
  pairing_le_busemann x z := bilinear_le_filtration_entry H x z
  dist_sq_le x p := two_point_distance_formula H x.1 p

end Ari_102.number_field_zeta_condition.PrimeMetricCones
