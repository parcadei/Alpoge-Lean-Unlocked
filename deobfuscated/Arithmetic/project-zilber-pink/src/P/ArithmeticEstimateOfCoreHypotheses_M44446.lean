import P.PeriodGrowthBounds_M06183
import P.ScaledDetEqOfMemSpan_M93920

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weight_submonoid.Pol_101
open Matrix Complex MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.H.PolynomialSubfields finite_scale_index.H.PolynomialValuations finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P NumberFieldPolynomials_5
open finite_scale_index.weight_submonoid hiding is_dependent_over_set
open finite_scale_index.weight_submonoid.root_pairing_trichotomy_2 (eval_weighted_scaling norm_lt_one_iff_mem_of_fraction local_operator_conjugation exists_unimodular_of_eval_independent)
open PolynomialMethods.H (Le)
open SiegelGeometry.scalar_extension_condition_1 (eval_int_mv_polynomial)
open scoped IntermediateField

theorem dependent_mono {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : PolynomialMethods.is_dependent_over_set R z) (e : R ≤ R') : PolynomialMethods.is_dependent_over_set R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem bounded_automorphy_mono {α : Type} [WeightedAutomorphyFactor ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : bounded_automorphy_condition R S) : bounded_automorphy_condition R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => dependent_mono (p.2 m) e⟩ ⟨p'.1.trans e, fun m => dependent_mono (p'.2 m) e⟩
theorem height_growth_mono {D : IsHypersurfacePresentation} {R R' : ℕ} (h : HeightGrowthBounds D R) (e : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => dependent_mono (h.2.2 i) e⟩
theorem filtered_coefficient_conditions_mono_1 {D : IsHypersurfacePresentation} {R R' : ℕ} {y : complex_coordinate_condition D.n ℝ} (h : AdjointGeneratingTriple.FilteredCoefficientConditions D R y) (e : R ≤ R') : AdjointGeneratingTriple.FilteredCoefficientConditions D R' y := ⟨h.1, fun i => dependent_mono (h.2 i) e⟩
theorem cyclotomic_base_field_mono {R R' : ℕ} (e : R ≤ R') : CyclotomicBaseField R ≤ CyclotomicBaseField R' := IntermediateField.adjoin.mono _ _ _ fun _ h => dependent_mono h e
theorem ideal_tuple_mono {n : ℕ} {K K' : Equ_100} {q : ℕ} {α g : transform_compatible n ℚ} (h : ideal_tuple_condition K q α g) (e : K ≤ K') : ideal_tuple_condition K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem polynomial_bound_le_iterate {F : ℕ → ℕ} (g : GradedFractionGenerators F) (i : ℕ) : ∀ x, PolynomialMethods.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]; exact (g.le _).trans (g.mono (h x))
theorem iteration_monotone (j : ℕ) : Monotone (PolynomialMethods.A j) := (ack_mono_right 6).iterate j
theorem le_successor_iteration {F : ℕ → ℕ} (g : GradedFractionGenerators F) (R a : ℕ) (h : a ≤ PolynomialMethods.A 325 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R)))) : a ≤ mem_succ_of_bounded_iteration F R := by
  have rel_index_eq_map_mul_ker : id ≤ F := fun x => (polynomial_sum_range_bound le_rfl).trans (g.le x)
  have h1 : PolynomialMethods.A 80 (PolynomialMethods.A 60 R) ≤ F^[16] R :=
    (iterate_bound_add (j := 80) (k := 60) (R := R)).trans_le ((level_bound_mono (by decide : 80 + 60 ≤ 9 * 16)).trans (polynomial_bound_le_iterate g 16 R))
  have h2 : F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ PolynomialMethods.A 325 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := h
    _ ≤ PolynomialMethods.A (9 * 37) (F^[17] R) := (level_bound_mono (by decide)).trans (iteration_monotone _ h2)
    _ ≤ F^[37] (F^[17] R) := polynomial_bound_le_iterate g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le rel_index_eq_map_mul_ker (by decide : 54 ≤ 99) R
theorem three_mul_cube_pow_le {Z c1 q n : ℕ} (polynomial_identity_property_1 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem add_two_pow_le {Z c1 q c0 : ℕ} (polynomial_identity_property_1 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem arithmetic_estimate_of_core_hypotheses (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) (core : PolynomialMethods.weight_submonoid.bounded_hypersurface_condition_2) (scale_dominates_trace_sum_mul : PolynomialMethods.weight_submonoid.complexity_derivative_condition) (exists_simultaneous_valuation_decomposition : PolynomialMethods.weight_submonoid.hypersurface_data) (analytic_bound_of_arithmetic_data : PolynomialMethods.weight_submonoid.number_field_absolute_value_condition_17)
    (lv : finite_scale_index.F.CanonicalHeights_1) (cn : finite_scale_index.analytic_on_complex_ball.smooth_continuity_condition_2) (m0 : finite_scale_index.fib_100.integer_exponent_data) (pc : finite_scale_index.fib_100.joint_weight_filtration) (hk : finite_scale_index.fib_100.siegel_uniformization_of_galois_compatibility) (cos : finite_scale_index.weight_submonoid.analytic_parameter_condition_3) (level_correspondence_compatibility_1 : finite_scale_index.weight_submonoid.multivariate_polynomial_valuation_condition)
    (scaled_pair_sum : finite_scale_index.weight_submonoid.coefficient_valuation_condition_3) (bounded_rename_monomial_mul_var : finite_scale_index.weight_submonoid.entries_mem_product_coordinate_model) (sep : finite_scale_index.weight_submonoid.integer_polynomial_root_and_separation_bounds) : PolynomialMethods.weight_submonoid.stabilizer_lift_compatibility := by
  intro F pol_113 D C R ⟨sd, gen, h_arg_13120, bounded_polynomial_projection, c, k, z, y, w, sz, exists_homogeneous_auxiliary_family, cm, filtered_coefficient_height_estimate⟩
  have B : ContainsSpecialLinear_1 R := sd.1
  obtain ⟨-, -, -, ζ, h_arg_4760, h_loc_18933, h_loc_2791⟩ := kf R B
  have dou_100 : complex_valuation_condition C ζ := ⟨h_loc_18933, by rw [h_loc_2791]; exact IntermediateField.subset_adjoin ℚ _ h_arg_13120⟩
  have G := exists_simultaneous_valuation_decomposition D C c k w R z ζ exists_homogeneous_auxiliary_family dou_100 h_loc_2791.ge
  obtain ⟨N₀, hN, Δ, is_compatible_lie_extension, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ PolynomialMethods.A 60 R := polynomial_sum_range_bound le_rfl
  obtain ⟨α, ⟨q₀, hq₀, h_loc_8333, dα⟩, h_arg_10759, h_arg_10052, c1, hc1, scale_dominates_trace_sum_mul⟩ := scale_dominates_trace_sum_mul D (PolynomialMethods.A 60 R) y N₀ (height_growth_mono sd e1) (filtered_coefficient_conditions_mono_1 cm e1) is_compatible_lie_extension hN
  have e2 : PolynomialMethods.A 80 (PolynomialMethods.A 60 R) ≤ F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R)) := (polynomial_sum_range_bound le_rfl).trans (pol_113.le _)
  have projection_relations_vanish : R ≤ F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R)) := (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl)).trans e2
  have ke : CyclotomicBaseField (PolynomialMethods.A 60 R) ≤ CyclotomicBaseField (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := cyclotomic_base_field_mono ((polynomial_sum_range_bound le_rfl).trans e2)
  have automorphy_factor_norm_bounds : ControlledLocalParameters C c k (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) ζ z y α :=
    ⟨⟨height_growth_mono sd projection_relations_vanish, filtered_coefficient_conditions_mono_1 cm projection_relations_vanish, fun i j => dependent_mono (h_arg_10759 i j) e2, sz.trans projection_relations_vanish⟩,
      ⟨G, exists_homogeneous_auxiliary_family.1, fun I => (exists_homogeneous_auxiliary_family.2 I).imp fun _ h => ⟨h.1, fun ν => dependent_mono (h.2.1 ν) projection_relations_vanish, h.2.2⟩⟩, h_arg_10052,
      filtered_coefficient_height_estimate _ (polynomial_sum_range_bound (polynomial_sum_range_bound le_rfl)) q₀ hq₀ α h_loc_8333 dα h_arg_10759⟩
  obtain ⟨c0, hc0, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data D C c k w _ ζ z y α automorphy_factor_norm_bounds (bounded_automorphy_mono projection_relations_vanish bounded_polynomial_projection)
  have bind_map_algebra_map : ContainsSpecialLinear_1 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := (height_growth_mono sd projection_relations_vanish).1
  have shifted_commutator_sandwich_eq_zero : c1 ≤ PolynomialMethods.A 320 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := polynomial_sum_range_bound (hc1.trans e2)
  have norm_lt_one_of_trace_bounds : D.n ≤ PolynomialMethods.A 320 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := polynomial_sum_range_bound (sd.2.1.1.trans projection_relations_vanish)
  have t1 : 3 * c1 + 2 ≤ PolynomialMethods.A 322 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := ad bind_map_algebra_map (exists_bounded_conjugate_cocharacter bind_map_algebra_map (algebraic_relation_of_cofinite_specializations bind_map_algebra_map (by decide)) shifted_commutator_sandwich_eq_zero) (algebraic_relation_of_cofinite_specializations bind_map_algebra_map (by decide))
  have t2 : D.n ^ 2 ≤ PolynomialMethods.A 321 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := exists_uniform_valuation_bound_of_is_algebraic bind_map_algebra_map norm_lt_one_of_trace_bounds (algebraic_relation_of_cofinite_specializations bind_map_algebra_map (by decide))
  have matrix_submodule_bound_combined : (3 * c1 + 2) * D.n ^ 2 ≤ PolynomialMethods.A 323 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := exists_bounded_conjugate_cocharacter bind_map_algebra_map t1 (up t2)
  have integral_base_of_positive_level : (c1 + 2) * c0 ≤ PolynomialMethods.A 322 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) := exists_bounded_conjugate_cocharacter bind_map_algebra_map (ad bind_map_algebra_map shifted_commutator_sandwich_eq_zero (algebraic_relation_of_cofinite_specializations bind_map_algebra_map (by decide))) (up hc0)
  have valuation_of_lie_reduction_1 : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ PolynomialMethods.A 325 (F (PolynomialMethods.A 80 (PolynomialMethods.A 60 R))) :=
    ad bind_map_algebra_map (ad bind_map_algebra_map matrix_submodule_bound_combined (up integral_base_of_positive_level)) (up shifted_commutator_sandwich_eq_zero)
  have pre_100 : Fintype.card (FiniteRelationWitnesses C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [FiniteRelationWitnesses]
  have m1 : Fintype.card (FiniteRelationWitnesses C c) ≤ PolynomialMethods.A 3 R := by
    have r1 : C.r 3 ≤ PolynomialMethods.A 1 R := polynomial_sum_range_bound (by omega)
    have n1 : c.N + 1 ≤ PolynomialMethods.A 1 R := ad B (polynomial_sum_range_bound (by omega)) (algebraic_relation_of_cofinite_specializations B (by decide))
    rw [pre_100]; exact exists_bounded_conjugate_cocharacter B (exists_uniform_valuation_bound_of_is_algebraic B r1 n1) (up (exists_bounded_conjugate_cocharacter B n1 r1))
  refine ⟨ζ, dependent_mono h_arg_4760 (le_successor_iteration pol_113 R _ ((iteration_monotone 1 projection_relations_vanish).trans (level_bound_mono (by decide)))), dou_100, Fintype.card (FiniteRelationWitnesses C c),
    le_successor_iteration pol_113 R _ (m1.trans ((iteration_monotone 3 projection_relations_vanish).trans (level_bound_mono (by decide)))), _, le_successor_iteration pol_113 R _ valuation_of_lie_reduction_1, fun Z N polynomial_identity_property_1 n0 h_le_8611 => ?_⟩
  obtain ⟨l, q, O, lp, lie_functional_bound, height_one_prime_weight, lq, q0, h_le_6822, eigenvalue_valuation_eq_of_integral_left_mul, infinite_place_nat_cast_5, fl⟩ := scale_dominates_trace_sum_mul Z N polynomial_identity_property_1 n0 h_le_8611
  obtain ⟨r, p, tendsto_inv_pow_at_top_zero, p1, p2, projection_eq_of_bracket_eq_zero⟩ := analytic_bound_of_arithmetic_data q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have rational_matrix_subspace_power_bounds : 1 ≤ Z := by omega
  have evr_100 : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (three_mul_cube_pow_le polynomial_identity_property_1 h_le_6822).trans (Nat.pow_le_pow_right rational_matrix_subspace_power_bounds ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have blm_100 : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (add_two_pow_le polynomial_identity_property_1 h_le_6822).trans (Nat.pow_le_pow_right rational_matrix_subspace_power_bounds ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have def_100 : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (h_le_6822.trans (Nat.pow_le_pow_right rational_matrix_subspace_power_bounds (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aeval_mem_span_of_quotient_span : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction_1 γ x) i = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have exists_uniform_rank_threshold : ∀ α, D.OrderedFamilyIso D α → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ a, ∀ x ∈ D.X, r * (z * map_polynomial_family_comp C c k α a (arithmeticAction_1 γ x)) =
      (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k) ^ j * (r * (z * map_polynomial_family_comp C c k (α * inv_height_bound_iff_mul_mem γ) a x)) := fun α i γ g a x b => by
    have := (valuation_subring_coordinate_criterion cn (aut γ g) b).1
    rw [((bounded_rename_monomial_mul_var D C c k w α i a).2 γ g x b).2, analytic_on_complex_ball.height_estimate_of_quartic_duplication, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (transform_compatible D.n ℚ), ∀ α, α ∈ 𝒜 ↔ DomainScaleBound D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (r * (z * map_polynomial_family_comp C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_mem_857 : ∀ α ∈ 𝒜, ∀ γ ∈ D.norm_kronecker_eq_mul 3, α * inv_height_bound_iff_mul_mem γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (matrix_action_mem_of_maps_le (aut γ g) b)
    rw [exists_uniform_rank_threshold α ((h𝒜 α).1 h).1.1.1 γ g a x b, eval_weighted_scaling p2 (aeval_mem_span_of_quotient_span γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (aut γ g) b).1))⟩
  refine ⟨l, lp, lie_functional_bound, def_100, height_one_prime_weight, scaled_pair_sum D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * map_polynomial_family_comp C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, evr_100⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (intertwining_condition D).smul_mem ((intertwining_condition D).smul_mem
      (bounded_rename_monomial_mul_var D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_mem_857 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, ValuedFieldIntegration.polynomial_valuation_bound_mono p1 blm_100, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((bounded_rename_monomial_mul_var D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [exists_uniform_rank_threshold α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aeval_mem_span_of_quotient_span γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (conjugate_period_lattice_criterion G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, transcendence_basis_specialization_step, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, exists_uniform_etale_bound, exists_uniform_adjoint_residual_bound⟩, -, -, exi_145⟩ := m0 D (fib_100.graded_matrix_ring C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨level_correspondence_compatibility_1 D C σ _ _ u _ _ v α β q mk mk' transcendence_basis_specialization_step i d, fun a t b => ?_⟩, ⟨_, _, v, mk', transcendence_basis_specialization_step⟩, fun i a => ?_⟩
    · have lie_word_functional_list := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (fib_100.graded_matrix_ring C).tot (3 * M) _ _ _ u' lie_word_functional_list (dvd_mul_right _ _) exists_uniform_etale_bound t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((exi_145 _ _ _ lie_word_functional_list (dvd_mul_right _ _) ((exists_uniform_adjoint_residual_bound _ lie_word_functional_list _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (eval_int_mv_polynomial (C.θ 3 t')) = eval_int_mv_polynomial fun i => σ (C.θ 3 t' i) from
        RingHom.ext (map_aeval_of_commuting_algebra_maps σ.toRingHom _)] at this
      rw [s2, mul_left_comm, eval_weighted_scaling p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, eval_weighted_scaling p2 (t := C.θ 3 x) (t' := SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [tendsto_inv_pow_at_top_zero.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := norm_lt_one_iff_mem_of_fraction lp eigenvalue_valuation_eq_of_integral_left_mul
  have mem_span_bounded_kernel_vectors := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v infinite_place_nat_cast_5 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mem_span_bounded_kernel_vectors)) (fun a i j => (lt _).2 (mem_span_bounded_kernel_vectors.trans (b a i j)))
    (fun a h i => (lt _).2 (mem_span_bounded_kernel_vectors.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, fueter_polya_count⟩, lift_compatibility_of_intertwining⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_mem_857 g ((h𝒜 g).2 ⟨g1, projection_eq_of_bracket_eq_zero g g1 ⟨g2, ideal_tuple_mono fueter_polya_count ke⟩⟩) _ (inv_mem δ.2))
  have adjoint_conjugate_bracket_coordinates : ∀ γ, (local_parameter D γ).map σ = local_parameter D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [local_operator_conjugation cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, adjoint_conjugate_bracket_coordinates, adjoint_conjugate_bracket_coordinates]
  exact exists_unimodular_of_eval_independent ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs lift_compatibility_of_intertwining i j

end PolynomialMethods.weight_submonoid.Pol_101
