import P.ExistsFactorialUnitThreshold_M26471
import P.MapMatrixAd_M10589
import P.FiniteFamilyOfLowerBound_M59743
import P.CompactChartedSpace_M76347

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
theorem _root_.PolynomialMethods.growth_subalgebra.exists_universal_support_polynomial : Non_101 (CompatibleLevelOperators · 3) parabolic_automorphism_condition_1 rfl := fun n l H σ R₀ hR sz => ⟨_, PolynomialMethods.growth_subalgebra.valuation_det_le_mul_prod σ sz (PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.g_of_lefschetz_and_symmetric_operators le_rfl ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := σ.g_of_lefschetz_and_symmetric_operators le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (map_unipotent_subtype A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.addition_formula_derivatives hS nd hs ((γ.universal_polynomial_eq_sum hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_matrix_generator _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.addition_formula_derivatives hS nd hs (γ'.theta_map_membership hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.PolynomialMethods.growth_subalgebra.rel : Non_101 (CompatibleLevelOperators · 3) siegel_family_number_field_valuation_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := exists_positive_level_bound σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨canonical_order_change_frame γ'.two, fun g h => ⟨γ'.product_automorphism_of_fixed_vectors h, matrix_entry_mem_1 γ.two h, (γ'.exists_right_inverse_mem h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.root_subgroup_add hi, (σ.adj_100 i).imp fun _ a => a.1, fun ν u a => torus_root_commutation ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.commute_local_parameter_pow hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (map_unipotent_subtype A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, map_matrix_generator _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.homogeneous_triple_comparison hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.tendsto_of_flat_valuation_transfer γ'.toPairedRepresentationBounds (γ'.homogeneous_triple_comparison d)⟩
theorem _root_.PolynomialMethods.growth_subalgebra.scaled_from_cols_weight_le : Non_101 (CompatibleLevelOperators · 4) scalar_extension_condition_1 rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, -, c2⟩ := exists_positive_level_bound σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.exists_image_pair_of_cartier
  have curve_point_vanishing_of_fiber_hypotheses := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, PolynomialMethods.growth_subalgebra.scaled_det_nat_abs_le σ sz hT.1 ‹_› hV, c0.trans_le curve_point_vanishing_of_fiber_hypotheses, fun _ R _ A ok => ?_⟩
  have γ := c2 _ curve_point_vanishing_of_fiber_hypotheses _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := c2 _ curve_point_vanishing_of_fiber_hypotheses _ ok.unit'
  refine ⟨fun g hg => group_generator_induction (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((canonical_order_change_frame γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, matrix_submodule_bound_combined⟩ := exists_right_inverse_mem_1 b
    refine ⟨t, b, _, mul_mem (root_element_mem (Ψ := Set.univ) hi trivial (mul_mem (matrix_entry_mem_1 γ.two (mem_group_of_mem_torus (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_mul_root t1, mul_assoc, mul_assoc, ← mul_assoc t', matrix_submodule_bound_combined, one_mul]
  obtain ⟨t, h, rfl⟩ := (map_top_torus_subtype A).ge ht
  refine (map_unipotent_subtype A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := exists_diagonal_of_mem ha
    obtain ⟨b, rfl⟩ := exists_diagonal_of_mem hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [transform_pow, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← span_power_bound_scales, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.exists_uniform_valuation_bound_of_is_algebraic ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← matrix_pow_prod_add_single]; exact mul_mem c d)
      (by simp [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [span_power_bound_scales]; exact γ.weight_element_mem_unipotent (Ψ := Set.univ) d trivial trivial _
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
theorem _root_.PolynomialMethods.growth_subalgebra.exi_138 : Non_101 (CompatibleLevelOperators · 3) eventual_linear_change_height_criterion rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, c1⟩ := exists_factorial_unit_threshold σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.exi_138 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.is_unit_lead_of_sign_blocks a b c.1 e⟩, fun _ => γ.root_coroot_comap_bound δ⟩
theorem _root_.PolynomialMethods.growth_subalgebra.algebraic_adjoin_of_dimension_gap : Non_101 (CompatibleLevelOperators · 7) zilber_pink_height_bound_13 rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_unit_threshold σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_factorial_parametrization_threshold σ sz hT.1
  have := σ.finite_weights_of_standard.to_subtype
  choose D D' hD using fun w : {w | complex_weight_condition_1 H w} => exists_generic_fiber_relations σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, spe_100⟩ : ∃ c, c ≤ CompatibleLevelOperators R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ CompatibleLevelOperators R₀ 6 ≤ c :=
    ⟨CompatibleLevelOperators R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | complex_weight_condition_1 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : transform_compatible n k, Com_101 H w.1 g g'}).image fun w => D w c spe_100).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c spe_100 a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [scaled_from_cols_weight_le, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : transform_compatible n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = scaled_from_cols_weight_le r d * k := fun d k => by
    rw [scaled_from_cols_weight_le, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, canonical_order_change_frame γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c spe_100 a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.product_automorphism_of_fixed_vectors b).1, s.hm.mul (γ.product_automorphism_of_fixed_vectors b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, tez_100, s, s', s1, s2⟩ := (γ.map φ).exists_generic_factorization (δ.map φ) (h2 c e2 _ u) (map_parabolic_lie_automorphism φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, tez_100⟩ c spe_100 ⟨_, _, u, _, _, s1⟩ R r hr
  have shifted_commutator_sandwich_eq_zero := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.exi_104 t.inv).mul h.2) (binary_lie_comparison_property.mul_reverse_mul_eq_one (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (Com_101.lift_unique_of_jacobian (δ.map φ) tez_100.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, tez_100⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, shifted_commutator_sandwich_eq_zero, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', evr_100, blm_100, -⟩ := γ.exists_right_inverse_mem b
  have mul_106 := mul_mem shifted_commutator_sandwich_eq_zero evr_100
  rw [mul_assoc, mul_assoc, blm_100, mul_one] at mul_106
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (γ.map φ).weight_action_mem_weyl_group (δ.map φ) (map_matrix_mem_top φ γ.two mul_106) (rational_adjoint_span_map φ ((t.mon.exi_104 t.inv).mul (hD _ c spe_100 a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.positive_system_stabilizer_trivial (binary_lie_comparison_property.bounded_product_of_standard σ) ad_mul_vec_eq_inclusion_mul_ad_mul_projection fun z p =>
    ⟨(σ.weight_range_and_lattice_congruence ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (tez_100.2.2 _)))⟩) y)
  rfl
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
theorem _root_.PolynomialMethods.growth_subalgebra.exists_three_factor_decomposition : Non_101 (CompatibleLevelOperators · 4) valuative_polynomial_hypothesis rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  classical
  obtain ⟨c, _, hc⟩ := eventually_separated_weights σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.exists_three_factor_decomposition (bounded_product_of_standard σ) (bounded_product_of_standard σ) hg
    exact ⟨u, a, s, iterated_twisted_derivation.N γ.toPairedRepresentationBounds b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.mem_twisted_derivation_of_mem a
    obtain ⟨evr_100, _, blm_100, -⟩ := γ.mem_twisted_derivation_of_mem b
    exact γ.sta_101 (parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds a1) (by simpa only [map_zero] using a2.operator_relations_of_anticommutation 0) evr_100 blm_100 p q e
  · obtain ⟨r, r1, r2⟩ := γ.exists_theta_addition_numerator (Λ := Λ) (hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact iterated_twisted_derivation.N γ.toPairedRepresentationBounds (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.mem_twisted_derivation_of_mem hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.PolynomialMethods.growth_subalgebra.exists_adjoint_orbit_coordinates : Non_101 (CompatibleLevelOperators · 4) valuation_ring_membership_and_factorization rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, hc⟩ := eventually_separated_weights σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  exact ⟨γ'.int hg, γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard σ) hg⟩
theorem _root_.PolynomialMethods.growth_subalgebra.signed_level_set_estimate : Non_101 (CompatibleLevelOperators · 4) valued_field_specialization_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, hc⟩ := eventually_separated_weights σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (PolynomialMethods.growth_subalgebra.pointed_extension_bound σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, shifted_commutator_sandwich_eq_zero, a3, rfl⟩ := γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard σ) hg
  obtain ⟨t', evr_100, blm_100⟩ := exists_right_inverse_mem_1 a2
  obtain ⟨u1, def_100, par_102⟩ := torus_normalizes_unipotent evr_100 a1
  obtain ⟨v, auxiliary_height_bound, polynomial_matrix_data_1⟩ := exists_right_inverse γ def_100
  obtain ⟨k', ideal_polynomial_data, hlo_149⟩ := exists_right_inverse_mem γ a3
  obtain ⟨mem_subfield_of_algebraic_sequence, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := torus_normalizes_unipotent hη def_100
  have e1 : t' * (u * t * shifted_commutator_sandwich_eq_zero) = u1 * shifted_commutator_sandwich_eq_zero := by rw [← mul_assoc, ← mul_assoc, par_102, mul_assoc u1, mul_eq_one_comm.1 blm_100, mul_one]
  have e2 : v * mem_subfield_of_algebraic_sequence * η = shifted_commutator_sandwich_eq_zero * k * k' := by
    rw [mul_assoc, ← curve_point_vanishing_of_fiber_hypotheses, ← mul_one u1, ← hlo_149, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, torus_mul_comm hη evr_100, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 polynomial_matrix_data_1, one_mul]
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_right_inverse γ (γ'.factors_mem_of_mul_entries (mul_mem auxiliary_height_bound c2) hη (e2 ▸ matrix_entry_mem_1 γ'.two (mul_mem (mul_mem a3 hk) ideal_polynomial_data))).1
  obtain ⟨e, -, rfl⟩ := mem_coordinate_space_iff.1 hη
  have p1 := γ'.intertwining_of_separated_weights hd h auxiliary_height_bound map_zeta_ratio_inv_action (by
    rw [← mul_one (z * v * _), ← polynomial_matrix_data_1, ← mul_assoc, mul_assoc _ _ u1, curve_point_vanishing_of_fiber_hypotheses, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 determinant_product_equations_of_fintype, one_mul])
  obtain ⟨v', p2, projection_eq_of_bracket_eq_zero⟩ := exists_right_inverse γ p1
  have pi := rpow_two_div_eq (H := H) 1 δ
  have spe_100 : H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * t' * (u * t * shifted_commutator_sandwich_eq_zero) = v' * H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * shifted_commutator_sandwich_eq_zero := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * u1), ← mul_eq_one_comm.1 projection_eq_of_bracket_eq_zero, mul_assoc v', mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic (-1) δ),
      ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 polynomial_matrix_data_1, mul_one]
  have q : ∀ {A B : transform_compatible n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.exists_uniform_valuation_bound_of_is_algebraic ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := matrix_mul_entry_mem (matrix_mul_entry_mem (matrix_entry_mem_1 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.exists_uniform_valuation_bound_of_is_algebraic ν δ) fun s t => by
      rw [Matrix.smul_apply, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact nonnegative_zpow_mem hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (matrix_entry_mem_1 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (unit_parameter_mem_top 1 δ) evr_100, fun i j => ?_⟩
  rw [spe_100, inv_eq_right_inv (mul_reverse_mul_eq_one (mul_reverse_mul_eq_one (mul_eq_one_comm.1 projection_eq_of_bracket_eq_zero) pi) hlo_149), ← mul_assoc k']
  exact ⟨q 1 h1 (mem_group_of_mem_valued_subfield p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) ideal_polynomial_data (mem_group_of_mem_valued_subfield p1) i j⟩
end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open IsLocalRing
theorem _root_.PolynomialMethods.growth_subalgebra.exists_factorial_unit_bound_1 {n l : ℕ} {H : WeightedLieBasis n l} (σ : Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * CompatibleLevelOperators R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → SeparatedWeightBounds H R ∧ ∀ Λ, finite_matrix_condition_1 H R Λ := by
  obtain ⟨c1, _, h1⟩ := eventually_separated_weights σ sz (PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear hR)
  obtain ⟨c2, _ : c2 ≤ CompatibleLevelOperators R₀ 3, -, h2⟩ := PolynomialMethods.growth_subalgebra.exi_138 n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (affine_relations_top_of_factorial_unit (is_unit_factorial_of_le_1 (by omega) u)) ν g ⟨?_, parabolic_lie_automorphism_of_mem γ.toPairedRepresentationBounds hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := exists_right_inverse_mem γ.toPairedRepresentationBounds hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open PolynomialMethods.growth_subalgebra (exists_factorial_unit_bound_1)
theorem _root_.PolynomialMethods.growth_subalgebra.operator_relations_of_anticommutation : Non_101 (CompatibleLevelOperators · 4) galois_level_intertwining_congruence rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound_1 σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_admissible_translate (valuation_ideal_data_of_condition d) hg
  obtain ⟨k', q', e⟩ := exists_right_inverse_mem γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', shifted_commutator_sandwich_eq_zero, bracket_quadratic_form_le, r1⟩ => γ'.weight_unique_of_lattice_relation (valuation_ideal_data_of_condition d) (b Λ) p p' (mul_mem q bracket_quadratic_form_le) (r.trans (mul_assoc k shifted_commutator_sandwich_eq_zero _ ▸ admissible_parameter_pair.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.PolynomialMethods.growth_subalgebra.countable_ad_cube_eq_neg_ad : Non_101 (CompatibleLevelOperators · 4) valuation_ideal_condition_2 rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  classical
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound_1 σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  obtain ⟨ρ, τ⟩ := valuation_bound_of_derivation_stability O.toSubring
  obtain ⟨s, nd, -, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.exists_theta_addition_numerator (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, matrix_transform_bound_mono_1⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [matrix_transform_bound_mono_1]
  have commuting_span_involution_bound : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let PolarizedPeriodData : (Fin n → ℕ) → Type := fun e => ∀ i, LieRepresentationData O ϖ ρ (e i)
  have coordinate_transform : ∀ e, Nat.card (PolarizedPeriodData e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_lifts_eq_residue_card_pow d τ, hq]
  haveI spec_sup_to_inverse : ∀ e, Finite (PolarizedPeriodData e) := fun e => Nat.finite_of_card_ne_zero (by rw [coordinate_transform]; positivity)
  let cs : transform_compatible n K → Set (transform_compatible n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_loc_16503 : PolarizedPeriodData e → Set (transform_compatible n K) := fun ξ => cs (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s fun i => (ξ i).1)
  let ψ : PolarizedPeriodData e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, PolarizedPeriodData (e - Pi.single p.2.1 1)) → Set (transform_compatible n K) := Sum.elim h_loc_16503 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (transform_compatible n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := exists_subring_matrix_lift γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.one_le_valuation_of_integral_ratios r1 r2 ν p
    obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := γ'.affine_chart_of_stalk_condition (valuation_ideal_data_of_condition d).mem (valuation_ideal_data_of_condition d).exists_fixed_tripotent_of_idempotent (valuation_ideal_data_of_condition d).hol_100 (b Λ) τ nd hs hu hy
    have iterate_ack_le_higher_ack : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← commuting_span_involution_bound (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, ist_101, ite_101, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, iterate_ack_le_higher_ack i⟩, trivial, ((scalar_extension_image_eq_map γ).2 iterate_two_pow_le_ack).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 ist_101⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((scalar_extension_image_eq_map γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← commuting_span_involution_bound (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 ist_101); have := ist_101.2; omega)]
        exact le_one_sub_inv_mul i ite_101
      · rw [Pi.single_eq_of_ne z]; exact iterate_ack_le_higher_ack j
    · rw [map_mul, mul_assoc]; exact iterate_two_pow_le_ack.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : PolarizedPeriodData e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => lift_eq_zero_of_level_zero τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← coordinate_transform, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_loc_16503 (fun ξ _ => hS ▸ ⟨_, list_product_mem (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      root_element_mem_1 (ne_zero_of_mem_transport ((hs i).1 p)) ((hs i).1 p).1 (by rw [commuting_span_involution_bound (e1 i p)]; exact (ξ i).2.2), congrArg cs (torus_mul_ordered_product _ _ _ _)⟩) (fun ξ _ coordinate_values _ f => ?_) fin
    have := ((scalar_extension_image_eq_map γ).1 f).mul (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (rpow_two_div_eq ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (eq_of_admissible_parameter_pair γ nd hs τ γ'.toPairedRepresentationBounds (z0 coordinate_values) (z0 ξ) (fun i => (coordinate_values i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, coordinate_transform] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (PolarizedPeriodData (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [coordinate_transform, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.PolynomialMethods.growth_subalgebra.lie_102 : Non_101 (CompatibleLevelOperators · 5) intermediate_field_valuation_extension_property rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _ : c ≤ CompatibleLevelOperators R₀ 4, -, h⟩ := PolynomialMethods.growth_subalgebra.countable_ad_cube_eq_neg_ad n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, evr_100, blm_100⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem evr_100 (natCast_mem _ _), by
    rw [← blm_100, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (projection_eq_of_bracket_eq_zero.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open PolynomialMethods.growth_subalgebra (exists_factorial_unit_bound_1)
theorem _root_.PolynomialMethods.growth_subalgebra.nondegenerate_level_four_frame : Non_101 (CompatibleLevelOperators · 4) bounded_root_factorization_over_valuation_ring rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound_1 σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), SeparatedWeightBounds H B → ∀ g ∈ iterated_twisted_derivation H Λ B,
    BoundedLatticePairs H B (entry_condition H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, bounded_lattice_pairs σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → BoundedLatticePairs H O.toSubring (entry_condition H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, le_one_sub_inv_mul, v', iterate_two_pow_le_ack, rfl⟩ := γ'.exists_unipotent_torus_factorization (b Λ) (bounded_product_of_standard σ) (bounded_product_of_standard σ) hg
    have p : ∀ {ν g}, g ∈ bounded_lattice_pairs_of_mem H Λ O.toSubring ν → BoundedLatticePairs H O.toSubring (entry_condition H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .bounded_lattice_pairs_of_mem γ'.toPairedRepresentationBounds h fun i p a q => ⟨ne_zero_of_mem_transport p, p.1, q⟩
    exact ((p a1).mul ad_eigenvector_blocks (hN Λ K _ γ' s a2)).mul ad_eigenvector_blocks (((p a3).mul ad_eigenvector_blocks (.tor le_one_sub_inv_mul)).mul ad_eigenvector_blocks (p iterate_two_pow_le_ack))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show BoundedLatticePairs H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have map_mod_principal : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.exists_bounded_integral_realization (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (matrix_entry_mem_1 γ'.two h s t) r1
    rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      uniformizer_zpow_mem_iff hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := rpow_two_div_eq (H := H) ν ϖ
  have adjoint_conjugate_bracket_coordinates : ∀ v ∈ homogeneous_pullback_vanishing Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_orthogonal_top_iff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ arithmetic_function_family_of_intertwining Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : admissible_parameter_pair H Λ O.toSubring (m * (u' * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ)) (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ) :=
    ((admissible_pair_of_weight_nonpos hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, filtration_antitone inf_le_left a2, commute_with_weight_operator a2 adjoint_conjugate_bracket_coordinates ϖ⟩
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := ((h1.symm γ).mul (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := exists_supported_product_coordinates γ'.toPairedRepresentationBounds nd hs a1
  rw [torus_mul_ordered_product, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at connected_invariant_open_comparison
  have projection_eq_of_bracket_eq_zero := coordinates_mem_of_matrix_mem γ γ'.toPairedRepresentationBounds nd hs (fun i q => by rw [p2 i q, mul_zero]) (connected_invariant_open_comparison ▸ matrix_entry_mem_1 γ'.two scaled_product_le_scaled_sq)
  refine ((((BoundedLatticePairs.F fun i q => ⟨ne_zero_of_mem_transport ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ projection_eq_of_bracket_eq_zero i⟩).mono e fun _ _ => id).mul map_mod_principal
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (mem_orthogonal_top_iff.1 q.2.1).1, q.2.2, mul_mem (nonnegative_zpow_mem hϖ (by rw [adjoint_conjugate_bracket_coordinates _ q.2.1]; omega)) q.2.2⟩)).mul map_mod_principal
    (.bounded_lattice_pairs_of_mem γ'.toPairedRepresentationBounds a3 fun i p a q => ⟨ne_zero_of_mem_transport p, p.1, q, mul_mem (nonnegative_zpow_mem hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.PolynomialMethods.growth_subalgebra.canonical_height_criterion : Non_101 (CompatibleLevelOperators · 4) weighted_irreducibility_automorphism_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound_1 σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, coordinate_integrality_condition_1 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.canonical_height_criterion (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IntegralValuations_3 (weighted_integrality_condition NumberFieldApproximationData)
theorem _root_.PolynomialMethods.growth_subalgebra.norm_group_error_le : Non_101 (CompatibleLevelOperators · 5) IntegralValuations_3.analytic_estimate_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_factorial_unit_threshold σ sz hT.1
  obtain ⟨c', _ : c' ≤ CompatibleLevelOperators R₀ 4, -, h2⟩ := PolynomialMethods.growth_subalgebra.operator_relations_of_anticommutation n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ exists_monic_division_degree_bound ok μ ν b m tez_100 twm_100 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, NumberFieldApproximationData H Λ O.toSubring ϖ ν (H.exists_uniform_valuation_bound_of_is_algebraic ν' ϖ) → RationalAndLocalMatrixData H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, NumberFieldApproximationData H Λ O.toSubring ϖ ν g → ∃ η, RationalAndLocalMatrixData H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        NumberFieldApproximationData H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, shifted_commutator_sandwich_eq_zero, k', mul_106, rfl⟩
      obtain ⟨η, a, d⟩ := σ.prime_quotient_substitution_relations Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.exists_weight_intertwiner a
      obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := γ'.exists_right_inverse_mem s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, binary_lie_comparison_property.dot_one_pos_of_nonneg q z⟩, _, mul_mem shifted_commutator_sandwich_eq_zero s1, _,
        mul_mem mul_vec_eq_zero_of_det_ne_zero mul_106, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, determinant_product_equations_of_pos, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.exists_uniform_valuation_bound_of_is_algebraic ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ exists_monic_division_degree_bound (ok.le le_add_self) _ (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := exists_monic_division_degree_bound
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.exists_uniform_correspondence_bound_1 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, le_one_sub_inv_mul⟩ := nb (-ν) _ twm_100
  have com_109 : H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * k * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ ∈ CompactChartedSpace H ν Λ O.toSubring ϖ :=
    mem_intertwining_set_iff.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, weight_neg_mul_weight, mul_one]⟩
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := γ'.exists_inverse_in_compact_chart com_109
  have iterate_two_pow_le_ack : r * b * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic (ν + μ') ϖ * y := by
    rw [← matrix_pow_prod_add_single, ← one_mul (_ * y), ← add_le_mul_add_div, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ),
      weight_neg_mul_weight, one_mul, mul_assoc _ k, ← mul_assoc k, ← le_one_sub_inv_mul, ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), binary_lie_comparison_property.rpow_two_div_eq, one_mul]
  obtain ⟨μ'', evr_100, t, blm_100, z, def_100, par_102⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, k', mul_106, rfl⟩ := tez_100
    exact ⟨_, mul_mem r1.1 shifted_commutator_sandwich_eq_zero, k', mul_106, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ CompactChartedSpace H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.exists_uniform_valuation_bound_of_is_algebraic η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.exists_inverse_in_compact_chart p
    obtain ⟨-, y', mixed_anticommutator_eq_scaled_delta, y2⟩ := mem_intertwining_set_iff.1 t1
    refine ⟨_, mul_mem mixed_anticommutator_eq_scaled_delta a3, ?_⟩
    rw [sub_eq_neg_add, ← matrix_pow_prod_add_single, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← iterate_two_pow_le_ack, e]
    simp only [← mul_assoc t', ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-η) ϖ), t2, weight_neg_mul_weight, one_mul]
  obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2⟩ := q blm_100 par_102
  obtain ⟨y'', h_le_4472, distinguished_value_2, -⟩ := γ'.exists_right_inverse_mem mixed_anticommutator_eq_scaled_delta
  obtain ⟨s, s1, s2⟩ := γ.exists_weight_intertwiner (σ.local_matrix_data_of_differences (Λ := Λ) (ν := ν + μ') (σ.weight_predicate_transfer (p := (· ≤ 1)) a1.symm m1) (σ.weight_predicate_transfer (p := (· ≤ 1)) evr_100.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, def_100, y'', h_le_4472, by rw [y2, mul_assoc, distinguished_value_2, mul_one]⟩))
  obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := γ'.exists_right_inverse_mem (filtration_antitone inf_le_left s1)
  have auxiliary_height_bound : r * b = t * s * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * (s' * z) := by rw [par_102, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, determinant_product_equations_of_pos, one_mul]
  have polynomial_matrix_data_1 := mul_mem blm_100 (growth_le_chart_bound s1)
  exact ⟨μ', _, _, _, γ.exists_weight_intertwiner a1, com_109, polynomial_matrix_data_1, mem_intertwining_set_iff.2 ⟨mul_mem mul_vec_eq_zero_of_det_ne_zero def_100, by simpa only [add_sub_cancel_right] using q polynomial_matrix_data_1 auxiliary_height_bound⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← auxiliary_height_bound, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.PolynomialMethods.growth_subalgebra.exists_transform_norm_le : Non_101 (CompatibleLevelOperators · 5) IntegralValuations_3.weighted_integrality_over_valuation_subring rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_factorial_unit_threshold σ sz hT.1
  obtain ⟨c', _ : c' ≤ CompatibleLevelOperators R₀ 4, -, h2⟩ := PolynomialMethods.growth_subalgebra.nondegenerate_level_four_frame n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have summand_witt_lift : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : transform_compatible n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ CompactChartedSpace H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, growth_le_chart_bound (mem_group_of_mem_torus ?_)⟩
    exact (cubic_splitting_bound fun ν u a b => Submonoid.mem_comap.2 (map_end_pow_apply C ν u ▸ unit_image_mem ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, evr_100, blm_100, def_100, par_102⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, map_matrix_generator _ t2, blm_100]; simp [mul_assoc], by rw [map_mul, map_matrix_generator _ t2, def_100]; simp [root_element_zero],
      mul_mem (root_element_mem_chart p1 p2 (mul_mem (cm _ projection_eq_of_bracket_eq_zero) summand_witt_lift) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ transpose_mul_form_eq_form_mul) summand_witt_lift)) par_102⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : transform_compatible n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, coeff_derivative_recurrence, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := evr_100 a j
    rw [List.length_cons]; omega
end finite_scale_index.growth_subalgebra
