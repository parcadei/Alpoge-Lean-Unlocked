import P.AnalyticAtOrbitCoordinates_M05292
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.RingMatrixProperty_M73320
import P.LocalProductBound_M37438
import P.EvenThetaDescentCondition_M59617
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix BoundedLieFiltration Polynomial
theorem ideal_matrix_criterion_of_valuation_bounds (hW : automorphic_norm_condition_1) (hI : growth_subalgebra.integral_membership_and_utk_decomposition) (hC : growth_subalgebra.valuation_ideal_condition_1) (hF : IntegralValuations_3.number_field_valuation_hypothesis_9) (hT : IntegralValuations_3.number_field_valuation_bound_condition) : lie_congruence_lift_with_growth_bounds := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.invariant_correspondence_bound
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + (s.s.N * integer_ring_criterion_of_saturation + integer_ring_criterion_of_saturation), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (exists_section_derivative_matrix r.exists_uniform_valuation_bound_of_is_algebraic.1.1))
  have ok : ∀ c, c < p → growth_subalgebra.AffineRelationSystem c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (is_unit_factorial_of_lt_prime_1 pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have exists_monic_division_degree_bound := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.valuation_ring_endomorphism := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have h_loc_4674 := h0 c0 le_rfl e.W (is_unit_factorial_of_lt_prime_1 pp hp (by omega))
  have γ := (h_loc_4674.map e.W.subtype).toPairedRepresentationBounds
  have h_loc_20216 := ((h_loc_4674.map e.W.subtype).map (C : e.K →+* e.K[X])).toPairedRepresentationBounds
  let 𝒦 := representation_unit_subgroup Λ e.W.toSubring γ
  let 𝒢 := representation_unit_subgroup Λ ⊤ γ
  let ℒ := representation_unit_subgroup Λ (mapRingHom e.W.subtype).range h_loc_20216
  let σ := lattice_span_locus_mono (n := e.s.N) e.σ.toRingHom
  let ι := lattice_span_locus_mono (n := e.s.N) e.W.subtype
  let π := fun ν => monomial_unit e.H ν e.ϖ
  have h_loc_15131 : ∀ ν, σ (π ν) = π ν := map_monomial_unit e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, map_equiv_map_symm e.σ x⟩
  have extend_matrix_subspace : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (map_equiv_map_symm e.σ.symm x))
    (map_mem_generated_group (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (sigma_mem_subring e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    map_mem_generated_group (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (sigma_mem_subring e a).2⟩
  have product_coordinate_model_of_automorphic_norm : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => map_mem_generated_group (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have intermediate_field_continuity : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => map_mem_generated_group (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have h_loc_21169 : ∀ ν, π ν ∈ 𝒢 := fun ν => growth_subalgebra.mem_group_of_mem_torus (A := ⊤) (growth_subalgebra.unit_image_mem ν (u := e.ϖ) trivial trivial)
  have h_loc_24946 : ∀ x ∈ 𝒦, ∃ y, valuation_transform_condition e.H Λ y.1 ∧ ι y = x := fun x => exists_unit_lifting_transform (A' := e.W.toSubring) hι h_loc_4674.toPairedRepresentationBounds fun a h => ⟨⟨a, h⟩, rfl⟩
  have filtration_height_data : ∀ h, e.SiegelGeometryCoreHypotheses Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, shifted_commutator_sandwich_eq_zero, j, derivation_coordinate_eq_sum, E⟩
    obtain ⟨h, rfl⟩ := (γ.product_automorphism_of_fixed_vectors a).1
    obtain ⟨k, rfl⟩ := (γ.product_automorphism_of_fixed_vectors shifted_commutator_sandwich_eq_zero).1
    obtain ⟨j, rfl⟩ := (γ.product_automorphism_of_fixed_vectors derivation_coordinate_eq_sum).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, shifted_commutator_sandwich_eq_zero, j, (extend_matrix_subspace j).1 derivation_coordinate_eq_sum, rfl, twisted_conjugation_cancel E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.CompatibleLieCongruences Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = bounded_bilinear_relation_complexity p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b evr_100 h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.product_automorphism_of_fixed_vectors a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (smul_iff_twisted_conjugacy (diagonal_eq_weight_matrix e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (h_loc_21169 e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) evr_100) (product_coordinate_model_of_automorphic_norm _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a evr_100 => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, shifted_commutator_sandwich_eq_zero, j, derivation_coordinate_eq_sum, rfl, rfl⟩ := filtration_height_data h a
    obtain ⟨g, g1, E⟩ := h_loc_24946 _ (inv_mem (mul_mem derivation_coordinate_eq_sum shifted_commutator_sandwich_eq_zero))
    refine ⟨j⁻¹.1, 𝒦.inv_mem derivation_coordinate_eq_sum, _, 𝒢.mul_mem a' (intermediate_field_continuity _ (inv_mem derivation_coordinate_eq_sum)), ⟨_, g1, rfl⟩, (smul_iff_twisted_conjugacy (σ := e.σ.toRingHom) (diagonal_eq_weight_matrix e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.product_automorphism_of_fixed_vectors evr_100).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b evr_100 h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, evr_100, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := filtration_height_data h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (intermediate_field_continuity _ k) (h_loc_21169 _)) (product_coordinate_model_of_automorphic_norm _ (intermediate_field_continuity _ j)))) (inv_mem (product_coordinate_model_of_automorphic_norm _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b evr_100 _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b evr_100 _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := padic_subfield_transport (p := p) (N := N) hι h_loc_4674.scaled_mul_mem_filtration (product_automorphism_of_fixed_vectors γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have decode_assignment : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, shifted_commutator_sandwich_eq_zero, k₂, mul_106, inverse_matrix_relations⟩, -⟩ := h2 Λ _ e.W e.ϖ exists_monic_division_degree_bound (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.product_automorphism_of_fixed_vectors shifted_commutator_sandwich_eq_zero).1
  obtain ⟨k₂, rfl⟩ := (γ.product_automorphism_of_fixed_vectors mul_106).1
  replace inverse_matrix_relations : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext inverse_matrix_relations
  obtain ⟨μ', k₀, k, j, -, m₀, mk, exists_uniform_theta_exponent, E2⟩ := h3 Λ _ e.W e.ϖ exists_monic_division_degree_bound (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (weight_add_degree_le e.toHomogeneousMonomialCircuit)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem shifted_commutator_sandwich_eq_zero) (inv_mem g1), _, (extend_matrix_subspace _).2 shifted_commutator_sandwich_eq_zero, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem mul_106 (inv_mem g2), _, 𝒦.inv_mem ((extend_matrix_subspace _).2 mul_106), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← decode_assignment, inverse_matrix_relations, map_mul, map_mul, h_loc_15131]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.product_automorphism_of_fixed_vectors m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.product_automorphism_of_fixed_vectors mk.1).1
  obtain ⟨j, rfl⟩ := (γ.product_automorphism_of_fixed_vectors exists_uniform_theta_exponent.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have translated_coordinate_estimate : ∀ ν x, IntegralValuations_3.weighted_integrality_condition e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(extend_matrix_subspace _).1 a.1, (extend_matrix_subspace _).1 (by rw [map_mul, map_mul, map_inv, h_loc_15131]; exact a.2)⟩
  have matrix_reduction_of_auxiliary_bounds : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (transform_compatible e.s.N e.K[X])ˣ, integral_matrix_polynomial_bound integer_ring_criterion_of_saturation U.1 ∧ lattice_span_locus_mono (evalRingHom 0) U = x ∧
      lattice_span_locus_mono (evalRingHom 1) U ∈ evaluation_unit_subgroup e.K e.s.N ∧ U ∈ ℒ ∧ (lattice_span_locus_mono C (π ν))⁻¹ * U * lattice_span_locus_mono C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := h4 Λ _ e.W e.ϖ exists_monic_division_degree_bound.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (h_loc_20216.product_automorphism_of_fixed_vectors u4).1
    exact ⟨U, u1, Units.ext mem_subfield_of_algebraic_sequence, growth_subalgebra.exists_diagonal_of_mem triple_sub_one_mul_eq_zero, u4, by rw [map_monomial_unit_1]; exact h_loc_20248⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := translated_coordinate_estimate _ _ mk
  replace exists_uniform_theta_exponent := translated_coordinate_estimate _ _ exists_uniform_theta_exponent
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := matrix_reduction_of_auxiliary_bounds ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem exists_uniform_theta_exponent.1 m₀.1), by convert inv_mem (mul_mem exists_uniform_theta_exponent.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := matrix_reduction_of_auxiliary_bounds _ _ mk
  have h_loc_1713 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => monomial_unit_add ν μ _
  rw [h_loc_1713] at mk le_mul_pow_succ_of_div_le
  obtain ⟨α, α', β, β', G, G', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, definable_exists_det_product, h_loc_2431⟩ := exists_quartic_duplication_matrix hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit i); omega)).1 hp) (diagonal_eq_weight_matrix e) (section_factor_comp_translation r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.1 r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.2)
    (valuation_transform_condition e.H Λ) 𝒦 (evaluation_unit_subgroup e.K e.s.N) ℒ (fun x a => (h_loc_24946 x a).imp fun _ a => a.2)
    (fun x a => (exists_unit_lifting_transform (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (h_loc_4674.map C).toPairedRepresentationBounds (fun _ a => a) a).imp fun _ a => ⟨map_aeval_matrix a.1 _, a.2⟩) (fun _ a => a)
    (fun x => map_mem_generated_group (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => map_mem_generated_group (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) h_loc_20216.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) extend_matrix_subspace map_mem_evaluation_unit_subgroup
    hγ ⟨h_loc_15131 _, h_loc_15131 _, h_loc_15131 _⟩ (by rw [← h_loc_1713, add_comm, h_loc_1713]) ⟨g1, shifted_commutator_sandwich_eq_zero, mul_106⟩ m₀ mk exists_uniform_theta_exponent u4 le_mul_pow_succ_of_div_le ⟨⟨_, rfl⟩, ⟨_, rfl⟩, triple_sub_one_mul_eq_zero, v3⟩ inverse_matrix_relations decode_assignment (Units.ext E2) mem_subfield_of_algebraic_sequence v2 u1 v1
    (map_canonical_polynomial (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* BasePointFreeForms 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, twisted_conjugacy_transport hι hσ (diagonal_eq_weight_matrix e) hγ (by simp) decode_assignment⟩,
    ⟨_, α, α', β, β', rfl, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, rfl⟩, definable_determinant_product_equations, h_loc_15742⟩, fun i j => projective_degree_iff_ratios_mem.1 ((definable_exists_det_product i j).mono ?_), fun i j => projective_degree_iff_ratios_mem.1 ((h_loc_2431 i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * integer_ring_criterion_of_saturation)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
