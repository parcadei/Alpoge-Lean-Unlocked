import P.FactorialMemPrimeOfLogNormBound_M92172
import P.MatrixBoundsOfEntrywiseApprox_M43356

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K Filter
open finite_scale_index.RankedValueSpace.A hiding finsupp_weight_bound
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem tangent_size.le {z : ℂ} (u : tangent_size x z) (l : x ≤ y) : tangent_size y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem pow_le_pow_mul_1 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem exists_projective_image_witness (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem generic_point_degree_comparison (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem mul_le_pow_add_of_le_pow_1 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem growth_subalgebra_mono {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : growth_subalgebra.G H Λ A ≤ growth_subalgebra.G H Λ A' :=
  sup_le (growth_subalgebra.cubic_splitting_bound fun ν _ a b => growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν (h a) (h b))) (growth_subalgebra.root_submonoid_le fun _ a b _ c => growth_subalgebra.root_element_mem_1 a b (h c))
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}

theorem level_correspondence_compatibility (E : AdicFiberLiftingHypotheses e) (exists_alg_equiv_of_fixed_values : ∀ P P' Q' : WittCoordinateLift e, RationalAndLocalMatrixData e.v.σ P P' → (RationalAndLocalMatrixData e.v.σ P Q' → RankedValueSpace.Eq P' Q') ∧
      ∀ g, RationalAndLocalMatrixData e.v.σ (P.exists_fraction_of_adjoin_eq g) (P'.exists_fraction_of_adjoin_eq (g.map e.σ))) (fr : ∀ (P : WittCoordinateLift e) h b, CompatibleLevelCorrespondences P h b → ∀ g ∈ growth_subalgebra.G e.H ⊤ ⊤,
      CompatibleLevelCorrespondences (P.exists_fraction_of_adjoin_eq g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.power_series_evaluation_condition x y F) (k : H.Equ_100)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (bracket_quadratic_form_le : q ∈ growth_subalgebra.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (definable_formula_exists_arrays : RingBifiltration e.H e.μ q) : MatrixReduction.Num_100 C e.v y ∧
      ∀ (P : WittCoordinateLift e) b γ, P.y = y → AnalyticParametrization P b γ → ∃ b', AnalyticParametrization (⟨y, 1, q * F⟩ : WittCoordinateLift e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let definable_exists_coordinates : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (valuation_bound_of_derivation_basis (definable_exists_coordinates _))
    obtain ⟨n0, i, n1⟩ := Q.coordinate_bound_pos_and_attained (C := C) e.v X
    have power_growth_estimate_of_le_pow := (n1.trans_le (le i)).antisymm (Q.theta_value_le_factorial_bound e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.exists_bounded_eliminant_of_invariant_family
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, power_growth_estimate_of_le_pow, show e.v.ν (x (g.f j)) = 1 from (valuation_bound_of_derivation_basis (definable_exists_coordinates _)).antisymm ((map_one e.v.ν).ge.trans
        (eval_eq_zero_iff_dvd.1 (((t2 j m).map definable_exists_coordinates).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (power_growth_estimate_of_le_pow ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, scale_growth_condition⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, h_arg_4130, h_mem_1711, c1, -⟩
  obtain ⟨c, G, z, monodromy_sup⟩ := E.monodromy_sup mk
  obtain ⟨a, map_tensor_action_1, j, x', xj, -, den, on⟩ := e.integral_matrix_bound_data.analytic_matrix_criterion_1 g m definable_exists_coordinates y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : transform_compatible e.s.N ℂ, scale_growth_condition = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, matrix_submodule_bound_combined⟩, com_109, h_loc_18639⟩ := exists_data_of_etale_solution monodromy_sup.2.1
    obtain ⟨δ, g, rfl⟩ := exists_witness_of_equiv_pullbacks u cd three_pos (curve_point_vanishing_of_fiber_hypotheses E.binary_cubic_covariant_holds) (mul_one (skew_adjoint_of_hermitian_contraction p α) ▸ (show a₀ = _ from t2) ▸ com_109)
    obtain ⟨κ, -, w⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound 3 3 a map_tensor_action_1 c monodromy_sup.2.1.1 _ _ _ _ _ _ o' (evaluation_condition_mul_transform g (matrix_action_eq_arithmetic_action δ y ▸ h_loc_18639))
    exact ⟨arithmetic_analytic_parametrization_base_change e h * κ, by rw [Matrix.mul_assoc, ← w]; exact matrix_submodule_bound_combined.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have relation_witness_weight : ∀ κ, ∀ b ∈ exists_subgroup_matrix_decomposition D p 3, EtaleSolution (⟨y, b, κ * F⟩ : WittCoordinateLift e) a x' κ := fun _ _ k => etale_solution_of_power_series map_tensor_action_1 polynomial_eq_self k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (analytic_composition_bound (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact valuation_bound_of_derivation_basis (e := e.toLoc) (⟨_, (e.valuation_le_pow_of_mem_pow _).2 ((e.v.fr _).1.trans_le (valuation_bound_of_derivation_basis (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have shifted_commutator_sandwich_eq_zero := mul_mem_matrix_set one_mem_matrix_set h_mem_1711
  have h_loc_22116 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := exists_equal_theta_data (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : WittCoordinateLift e)) (matrix_relation_of_eq w :)
    exact (E.etale_solution_reindex_iff (etale_solution_reindex_iff (relation_witness_weight κ _ shifted_commutator_sandwich_eq_zero) ((exists_alg_equiv_of_fixed_values _ _ _ c1).1 ⟨a, x', x', κ, relation_witness_weight κ 1 one_mem_matrix_set, relation_witness_weight _ _ shifted_commutator_sandwich_eq_zero, fx, y', u, u', F'', mk, li, w'⟩))
      (relation_witness_weight _ _ shifted_commutator_sandwich_eq_zero) IsBoundedIndependentPresentation.exists_root_reflection_matrix).2
  obtain ⟨w, i, G', rfl, -, h_arg_6387⟩ := E.multilinear_product_transform monodromy_sup one_mem_eventual_transform_1 (by rw [val_151]; exact relation_witness_weight κ 1 one_mem_matrix_set)
  rw [val_151] at h_arg_6387
  generalize h * bounded_weighted_family_estimate e i = h' at h_arg_6387
  obtain rfl := (E.etale_solution_reindex_iff (relation_witness_weight κ 1 one_mem_matrix_set) h_arg_6387.2.1 IsBoundedIndependentPresentation.exists_root_reflection_matrix).2
  have hσ : is_term_fintype_sum e h' = h' := matrix_base_change_injective ((Matrix.ext fun i j => e.hK.1 _).trans h_loc_22116.symm)
  obtain ⟨_, bounded_analytic_chart_of_prime, valuation_ideal_data_of_condition⟩ := E.G
  obtain ⟨t, ht⟩ := (bounded_analytic_chart_of_prime.two (map_natCast e.ι _ ▸ valuation_ideal_data_of_condition.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (growth_subalgebra.exists_unit_lifting_transform _ h2 ⊤).ge bracket_quadratic_form_le
  obtain ⟨q', eva_104, definable_exists_finite_coefficient_data⟩ : ∃ q' ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e q') :=
    ⟨_, growth_subalgebra.map_matrix_mem_top (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have h_loc_17593 : is_term_fintype_sum e (bounded_weighted_family_estimate e q') = bounded_weighted_family_estimate e q' := matrix_base_change_injective (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ definable_exists_finite_coefficient_data i j] at this))
  rw [definable_exists_finite_coefficient_data] at definable_formula_exists_arrays ⊢
  obtain ⟨a1, a2, a3⟩ := E.algebraic_adjoin_of_dimension_gap (.id _) eva_104
  have d := fun {g} (m : g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring e.K)) => analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.algebraic_adjoin_of_dimension_gap e.W.subtype h_arg_6387.1).2.1
  have map_mem_growth_subalgebra_1 : is_term_fintype_sum e (bounded_weighted_family_estimate e q' * h'⁻¹) = bounded_weighted_family_estimate e q' * h'⁻¹ := by
    rw [map_mul, h_loc_17593, show is_term_fintype_sum e h'⁻¹ = (is_term_fintype_sum e h')⁻¹ from map_weighted_eval_sum_iff (d h_arg_6387.1) _, hσ]
  have mk' := fr _ _ _ h_arg_6387.mk _ g1
  have c2 := (exists_alg_equiv_of_fixed_values _ _ (WittCoordinateLift.mk y 1 F) c1).2 (bounded_weighted_family_estimate e q' * h'⁻¹)
  rw [show (bounded_weighted_family_estimate e q' * h'⁻¹).map e.σ = _ from map_mem_growth_subalgebra_1] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d h_arg_6387.1)] at mk'
  have valuation_bound_polynomial_eval : arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e q') * F = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e q' * h'⁻¹) * (arithmetic_analytic_parametrization_base_change e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d h_arg_6387.1)]
  have f1 : RingBifiltration e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (definable_formula_exists_arrays i j l))
  rw [valuation_bound_polynomial_eval]
  refine ⟨_, rfl, ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨q', eva_104, rfl⟩, a1.1.1.map (bounded_weighted_family_estimate e), induced_homology_map f1 _, mk'⟩, show is_term_fintype_sum e _ = _ by
    rw [map_mul, map_mul, show is_term_fintype_sum e _⁻¹ = (is_term_fintype_sum e _)⁻¹ from map_weighted_eval_sum_iff (d g1) _, map_mem_growth_subalgebra_1, show is_term_fintype_sum e b = b from h_arg_4130], h_mem_1711, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.monodromy_sup mk'
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := E.exists_group_factorization m''
  have h_loc_7095 := (E.K ⊤).g_of_lefschetz_and_symmetric_operators _ _ E.coordinate_weight.2 (Ideal.mem_span_singleton_self _)
  have s1 := h_loc_7095.directional_difference_product_bound (p := p) (exists_nonzero_product_inv_mem f1 (analytic_at_det_of_entries a1))
  have s2 : bounded_weighted_family_estimate e (valuation_of_directional_difference p e.H e.μ q'⁻¹) * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ = e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ * bounded_weighted_family_estimate e q'⁻¹ := smul_cancel_of_regular is_regular_prime_cast (by
    have := congrArg (bounded_weighted_family_estimate e) s1
    rw [map_mul, map_mul, show bounded_weighted_family_estimate e (bounded_bilinear_relation_complexity p e.H e.μ e.W) = _ from map_canonical_polynomial _] at this
    obtain ⟨d1, d2⟩ := bilinear_complexity_mul_eq_prime_smul (finsupp_weight_bound e.toHomogeneousMonomialCircuit) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (bounded_bilinear_relation_complexity _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have exists_uniform_valuation_bound_of_is_algebraic : e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ ∈ growth_subalgebra.G e.H ⊤ ⊤ := growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial)
  have mul_vec_eq_zero_of_det_ne_zero := E.bounded_generated_family_transfer (h_loc_7095.valuation_transform_of_commute E.coordinate_weight.1 (eval_fixed_of_mem a1) s1) ((E.algebraic_adjoin_of_dimension_gap e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (bounded_weighted_family_estimate e _) (d exists_uniform_valuation_bound_of_is_algebraic), s2]
    exact mul_mem (mul_mem exists_uniform_valuation_bound_of_is_algebraic ((E.algebraic_adjoin_of_dimension_gap (.id _) a2).2.2 _)) (E.algebraic_adjoin_of_dimension_gap e.W.subtype exists_uniform_valuation_bound_of_is_algebraic).2.1)).2.2 _)
  refine ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨_, mul_mem eva_104 (mul_mem l1 mul_vec_eq_zero_of_det_ne_zero), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (bounded_weighted_family_estimate e q') (_ * _), mul_assoc (bounded_weighted_family_estimate e l), s2, ← mul_assoc (bounded_weighted_family_estimate e l), ← exists_square_decomposition_of_quartic, h_loc_17593, mul_assoc _ (bounded_weighted_family_estimate e q'),
    ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem inner_pow_adjoint (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) : number_field_descent_condition := by
  intro S fib _ exists_bounded_degree_coefficients _ fb red integral_prime_property_1 integral_prime_of_group_and_rationality associated_valuation subfield_bound_of_relation_witness integer_ring_analytic_bound hgt affine_relation_arithmetic_action van_200 D complexity_select_option congruent_up_to_unit_transfer g ζ z
  obtain ⟨c1, -, h1⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D _ g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, h5⟩ := integral_prime_property_1 D _ g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, abv_100⟩ := integral_prime_of_group_and_rationality D _ g complexity_select_option
  obtain ⟨c2, h2⟩ := hgt D g complexity_select_option (associated_valuation D complexity_select_option congruent_up_to_unit_transfer)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, m, h3⟩ := affine_relation_arithmetic_action g.toHomogeneousMonomialCircuit
  have admissible_polynomial_family_estimate := g.matrix_specialization_of_nonzero_coord.2.2.2
  have := admissible_polynomial_family_estimate.fin.2.1
  choose n c r adjoin_image_eq_top_of_base_change h0 using fun a : integral_matrix_polynomial_bound.IntegerRingDomain (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose integer_ring_criterion_of_saturation h4 using van_200
  obtain ⟨c₀, hc⟩ := (admissible_polynomial_family_estimate.fin.1.image fun a => ((c a + c2 + 2) * (curve_point_vanishing_of_fiber_hypotheses + 1) + 1) * integer_ring_criterion_of_saturation (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation).factorial + 0) + 1 + curve_point_vanishing_of_fiber_hypotheses * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de evaluate_at => ?_⟩
  obtain ⟨a, map_tensor_action_1, x, F, o⟩ := admissible_polynomial_family_estimate.gen y i.1
  replace hc := hc ⟨a, map_tensor_action_1, rfl⟩
  obtain ⟨k', evr_100, blm_100, def_100, par_102⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := h2 a map_tensor_action_1 x y F k η U t B o i ho ge de evaluate_at
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, Λ, -, q0, eva_104⟩ := subfield_bound_of_relation_witness D g.toHomogeneousMonomialCircuit F y (zero_free_polydisc_zero_iff.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, exists_factorial_unit_threshold_of_std⟩ := g.hH.1.exists_factorial_unit_threshold_of_std
  have γ := (exists_factorial_unit_threshold_of_std _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have eta_pos := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have integral_base_of_positive_level := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast def_100 : _ ≤ (c a : ℝ) * _).trans (mul_le_pow_add_of_le_pow_1 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_loc_7735, h_loc_22604, h_loc_17425, h_le_44, q', definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q bracket_quadratic_form_le blm_100 (exists_projective_image_witness t1 integral_base_of_positive_level (by omega))
    (fun l i j => tangent_size.le (l1 l i j) (exists_projective_image_witness t1 le_rfl (by omega))) (fun σ u z v => (exists_square_decomposition_of_quartic _).1 (integer_ring_analytic_bound D g complexity_select_option a map_tensor_action_1 x y F U t σ o ge
      (adjoin_image_eq_top_of_base_change a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (par_102 (some i)).1) z ((exists_square_decomposition_of_quartic z).2 v))) definable_formula_exists_arrays fun z => by
      rw [← exists_square_decomposition_of_quartic, ← eva_104]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors bracket_quadratic_form_le).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (curve_point_vanishing_of_fiber_hypotheses + (c a + 1)) := (by exact_mod_cast h_loc_17425 : _ ≤ (curve_point_vanishing_of_fiber_hypotheses : ℝ) * _).trans (mul_le_pow_add_of_le_pow_1 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ tangent_size (T ^ ((c a + c2 + 2) * (curve_point_vanishing_of_fiber_hypotheses + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_loc_7735 (par_102 i).1, tangent_size.le (par_102 i).2 (exists_projective_image_witness t1 (mul_le_pow_add_of_le_pow_1 t1 (by linarith) matrix_submodule_bound_combined) (by nlinarith))⟩, fun i => ⟨(h_le_44 i).1, tangent_size.le (h_le_44 i).2
      (exists_projective_image_witness t1 (pow_le_pow_mul_1 (by positivity) (generic_point_degree_comparison t1 (exists_projective_image_witness t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ curve_point_vanishing_of_fiber_hypotheses.le_succ))⟩⟩
  obtain ⟨r₀, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_loc_22604 (exists_projective_image_witness t1 integral_base_of_positive_level (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have pair_eq_code_of_equality := (c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation).factorial_pos
  refine ⟨r₀ * _, _, exists_extension_matrix_data, mul_pos tendsto_inv_pow_at_top_zero pair_eq_code_of_equality, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (evr_100.trans h_loc_7735)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_loc_17425).trans ((Nat.mul_le_mul_left _ def_100).trans
      (mul_assoc curve_point_vanishing_of_fiber_hypotheses _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact exists_projective_image_witness t1 (generic_point_degree_comparison t1 (exists_projective_image_witness t1 (r1.trans (pow_le_pow_mul_1 (by positivity) (generic_point_degree_comparison t1 (exists_projective_image_witness t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (exists_projective_image_witness t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (mul_le_pow_add_of_le_pow_1 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl valuation_eq_uniformizer_pow_2 fx
  have l : c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation < p := not_le.1 fun u => valuation_eq_uniformizer_pow_2 ((prod_vars_is_homogeneous.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := add_le_mul_add_div p e.v fun u => valuation_eq_uniformizer_pow_2 (u.mul_right _)
  have exists_alg_equiv_of_fixed_values := abv_100 p e rfl (by omega) 1
  simp only [pow_one] at exists_alg_equiv_of_fixed_values
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have combine_algebra_blocks : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuation_le_pow_of_mem_pow _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (level_correspondence_compatibility (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((exists_alg_equiv_of_fixed_values P).2 P' u).1 P Q' v).1 polynomial_eq_self, ((exists_alg_equiv_of_fixed_values P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) map_tensor_action_1 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (adjoin_image_eq_top_of_base_change a (A.comap x) fun i => combine_algebra_blocks (.inl (some i))) (growth_subalgebra_mono (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => combine_algebra_blocks (.inr i))) definable_exists_finite_coefficient_data)
    normal_level_polynomial_bound).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors (adjoin_range_comp_eq_top definable_exists_finite_coefficient_data)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((exists_square_decomposition_of_quartic w).trans (definable_determinant_product_equations w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors (adjoin_range_comp_eq_top definable_exists_finite_coefficient_data)).1).eq_iff

end finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
