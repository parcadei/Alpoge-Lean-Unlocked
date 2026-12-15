import P.ExistsChartForParameterFiber_M42646
import P.NormKroneckerEqMul_M18682

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.P
open SiegelGeometry is_admissible_matrix Matrix Complex MvPolynomial
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht definable_coordinate_bounds complex_vector_height integral_differential_tensor_lattice)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PolynomialMatrix_4.E
variable {g r M R : ℕ}

structure IrreducibleChartCriterion : Prop where
  G : ValuationGrowthHypotheses
  l : ComplexMatrixIdentities
  rk : weierstrass_rational_function_3
  combine_algebra_blocks : admissible_weight
  period_lattice_transform : valuation_family_scalar_condition
  h0 : integral_differential_tensor_lattice
  good : square_corner_number_field_polynomial_condition
  alg : ∀ g M, Ari_100 9 g M → ∀ r 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), D.NaturalScalarFamilyCondition
  pair : ∀ g M, Ari_100 9 g M → ∀ r (𝔮 𝔟 h_arg_4013 : Lie (g + r)) admissible_subobject (a a' : WittCoordinateLift (g + r)), LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject → is_admissible_matrix.SmallRangeSequence 𝔮 a →
    a' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔟 a → is_admissible_matrix.SmallRangeSequence h_arg_4013 a' → ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) (D₁ : dist_le_of_observable_family_close g r M admissible_subobject), bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → coordinate_field_relation_1 F.Alg_100 (D.θ a) (D₁.θ a')

theorem representation_bound_mono_1 {R' : ℕ} (h : rep_top_eq_smul g r M R) (l : R ≤ R') : rep_top_eq_smul g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem encoding_size_mono {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} {R' : ℕ} (h : EncodingSizeBounds D R) (l : R ≤ R') : EncodingSizeBounds D R' :=
  ⟨representation_bound_mono_1 h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem contains_special_linear_and_level_le {k : ℕ} (lv : Ari_100 k g M) (h : rep_top_eq_smul g r M R) : ContainsSpecialLinear_1 R ∧ M ≤ R :=
  ⟨((Ari_100.exi_138 g).E k).mono (lv.le.trans ((PolynomialMatrix_4.le_expansion 95 M).trans h.1)), (PolynomialMatrix_4.le_expansion 95 M).trans h.1⟩

theorem card_admissible_matrix_le (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (is_admissible_complex_matrix g r M)) := by
  have a : Le 0 R r := Le.measure_singleton_eq_zero (by omega)
  have b : Le 0 R g := Le.measure_singleton_eq_zero (by omega)
  refine Le.hei_100 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.exists_exponential_counting_parameters).mono.mul ((Le.measure_singleton_eq_zero h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem automorphism_preserves_double_pair_locus (G : ValuationGrowthHypotheses) {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (al : D.NaturalScalarFamilyCondition) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : FiniteMatrixPresentation R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (dou_100 M) = dou_100 M) {p p' : WittCoordinateLift (g + r)} (c : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ p p') (m : p ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a)
    (off_diagonal_entry_eq_zero : ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) p) : D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p') = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) ∧ p' ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a ∧
      ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) p' ∧ definable_coordinate_bounds (D.θ p') = fun i => σ (definable_coordinate_bounds (D.θ p) i) := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨tensor_valuation_bound, coordinate_ratio_bound⟩ := (deriv_eq_sub_base_value ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((filtration_family_bound _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).ofl_100 subset_rfl)
  exact ⟨derivation_coordinate_eq_sum, tensor_valuation_bound.1 m, fun k => off_diagonal_entry_eq_zero (coordinate_ratio_bound k), (coordinate_estimate_eq c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem exists_uniform_valuation_bound_of_is_algebraic {U e : ℕ} {y X : ℝ} (hU : ContainsSpecialLinear_1 U) (hX : 2 ≤ X) (frame_residual : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ frame_residual h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem growth_le_pow {U : ℕ} (hU : ContainsSpecialLinear_1 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact exists_exponential_counting_parameters hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def submodule_growth_condition (g r M s : ℕ) : Prop := ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) R, EncodingSizeBounds D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), FiniteMatrixPresentation R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a, 0 ≤ t →
    finite_feature_condition a t → ideal_tuple_condition (Sum.elim a (definable_coordinate_bounds (D.θ p))) d → ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) p → D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) < s →
    finite_feature_condition (definable_coordinate_bounds (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem con_101 (H : IrreducibleChartCriterion) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (iso : square_corner_polynomial_hypothesis) (polynomial_matrix_of_admissible : finite_polynomial_family_for_frames) (exists_uniform_integral_span_bound : number_field_height_condition_12) (submodule_of_analytic_continuation_1 : rational_local_matrix_span_bound) (h_arg_2323 : polynomial_height_hypothesis_1) (lv : Ari_100 9 g M) {s : ℕ}
    (ih : submodule_growth_condition g r M s) : submodule_growth_condition g r M (s + 1) := by
  intro 𝔲 D R lie_representation_subquotient μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg off_diagonal_entry_eq_zero sd
  obtain ⟨exi_138, conjugate_orbit_condition⟩ := contains_special_linear_and_level_le lv lie_representation_subquotient.1
  have h_loc_17560 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M h_loc_17560).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, PolynomialMatrix_4.exp_iterate_add]
    exact PolynomialMatrix_4.exp_bound_mono (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (PolynomialMatrix_4.le_expansion 190 _).trans_eq hb.symm
  have analytic_at_of_local_condition : E 350 R ≤ b := (PolynomialMatrix_4.le_expansion _ _).trans l1
  have lR : R ≤ b := (PolynomialMatrix_4.le_expansion _ _).trans analytic_at_of_local_condition
  have map_polynomial_family_comp := exi_138.mono lR
  have weight_sequence_element_2 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (PolynomialMatrix_4.exists_alg_hom_of_relations _ h).trans_eq hU.symm
  have h_loc_2271 : b ≤ U := weight_sequence_element_2 (PolynomialMatrix_4.le_expansion _ _)
  have h_loc_11802 : (b : ℝ) ≤ U := Nat.cast_le.2 h_loc_2271
  have h_loc_10033 := map_polynomial_family_comp.mono h_loc_2271
  have mem_subfield_of_algebraic_sequence : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_loc_10033
  rcases exists_uniform_integral_span_bound g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R lie_representation_subquotient μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (conjugate_order_of_bounded_features H.h0 (dg.reindex_bounded_family le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (conjugate_order_sum_bound H.h0 dg) off_diagonal_entry_eq_zero with
    h | ⟨σ, p', 𝔫, s1, s2, exists_alg_equiv_of_fixed_values, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩
  · refine fun i => (((conjugate_integral_order_spec H.h0 h).2.1 (.inr i)).trans (growth_le_pow h_loc_10033 log_product_ratio_le_matrix_bound ?_)).trans fin
    exact (exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 log_product_ratio_le_matrix_bound (by positivity) (by nlinarith) (analytic_at_of_local_condition.trans h_loc_2271)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, h_arg_994⟩ := automorphism_preserves_double_pair_locus H.G (al 𝔲 D) h𝒢 s1 s2 exists_alg_equiv_of_fixed_values hp off_diagonal_entry_eq_zero
  have graded_family_intertwining : ideal_tuple_condition (Sum.elim a (definable_coordinate_bounds (D.θ p'))) d := (dg.map σ).reindex_bounded_family le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [h_arg_994]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, h_arg_4013, admissible_subobject, D₁, γ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742⟩ := submodule_of_analytic_continuation_1 g M h_loc_17560 r _ (representation_bound_mono_1 lie_representation_subquotient.1 (PolynomialMatrix_4.le_expansion _ _)) 𝔲 𝔫 p' n1 power_growth_estimate_of_le_pow mixed_sum_le_cube
  obtain ⟨q, w, matrix_relation_of_mem, -⟩ := definable_exists_finite_coefficient_data.ex p' bracket_quadratic_form_le
  obtain ⟨ν, hν, ρ, 𝒬, block_projection_1, project_tail_blocks, h_arg_514⟩ := h_arg_2323 g M lv r _ normal_level_polynomial_bound.1 𝔮 𝔟 h_arg_4013 admissible_subobject γ p' definable_exists_finite_coefficient_data bracket_quadratic_form_le definable_determinant_product_equations h_loc_15742
  rw [← hb] at hν block_projection_1 project_tail_blocks
  obtain ⟨h_loc_7310, rho_eq_of_mem_level_two, -⟩ := conjugate_integral_order_spec H.h0 project_tail_blocks
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := coordinate_derivative_of_simple_root H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = galois_equivariant_correspondence_growth.dou_100 M by rw [galois_equivariant_correspondence_growth.dou_100]; push_cast; rfl] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, specialize_integer_variables, local_orbit_comparison⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = galois_equivariant_correspondence_growth.dou_100 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (galois_equivariant_correspondence_growth.dou_100 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (galois_equivariant_correspondence_growth.dou_100 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.combine_algebra_blocks g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' bracket_quadratic_form_le.1).2 none
  obtain ⟨c', hc'⟩ := (off q matrix_relation_of_mem.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually bracket_quadratic_form_le.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.eval_ne_zero_iff_eventually matrix_relation_of_mem.1)
  have nb : is_admissible_matrix.lie_subspace_compatible 𝔟 p' := (((H.l.module_condition_1 g r).2.2 p' bracket_quadratic_form_le.1).2.2.2.1 𝔟 fun A h => bracket_quadratic_form_le.2.1 A (definable_exists_finite_coefficient_data.le.1 h)).2
    ((bracket_quadratic_form_le.transform_subobject_le_lie H.l).trans definable_exists_finite_coefficient_data.le.2.1)
  have full := compatible_lie_subspaces H.l nb ((((H.l.module_condition_1 g r).2.2 p' bracket_quadratic_form_le.1).2.2.2.2.2 𝔲 D.symm).1.exists_spanning_field_generators H.l) (eva_104.subset.trans polynomial_bound_by_sixth_power)
  have pos := (compatible_lie_subspaces H.l n1 nb eva_104.superset).trans (dyadic_bound_mono inf_le_right p')
  have signed_prime_index : Le 0 b b := Le.measure_singleton_eq_zero le_rfl
  have f1 := encoding_size_mono lie_representation_subquotient lR
  have f2 := encoding_size_mono normal_level_polynomial_bound l1
  have par_102 : 4 * b ≤ E 1 b := PolynomialMatrix_4.valuation_comparison_of_relations map_polynomial_family_comp (Le.mul Le.exists_exponential_counting_parameters signed_prime_index).mono
  have h_le_3374 : 65536 ≤ b := map_polynomial_family_comp
  have n0 := f1.2.1
  have h_loc_22588 := f2.2.1
  have admissible_of_bounded_matrix_tests : Fintype.card (is_admissible_complex_matrix g r M ⊕ is_admissible_complex_matrix g r M) + b ≤ E 1 b := by
    have k := card_admissible_matrix_le (conjugate_orbit_condition.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact PolynomialMatrix_4.valuation_comparison_of_relations map_polynomial_family_comp ((k.add k).add (Le.measure_singleton_eq_zero le_rfl)).mono
  let S : LocalMatrixApproximation g r M (E 1 b) :=
    { 𝔲 := 𝔲, admissible_subobject := admissible_subobject, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, h_arg_4013 := h_arg_4013, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (polynomial_matrix_of_admissible g M h_loc_17560 r R lie_representation_subquotient.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := PolynomialMatrix_4.exists_alg_hom_of_relations 1 ((PolynomialMatrix_4.exp_bound_mono (by norm_num) R).trans analytic_at_of_local_condition)
        ⟨closed_embedding_of_bounds_le (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      total_degree_aeval_le_sq := fun T h => ⟨(((H.period_lattice_transform g r M _ _ go 𝔲 D).2.1 F.Alg_100).2.2 T h).2.2.1 inferInstance,
        (((H.period_lattice_transform g r M _ _ go admissible_subobject D₁).2.1 F.Alg_100).2.2 T h).2.2.1 inferInstance⟩
      exists_invariant_of_bounded_degree := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' definable_exists_finite_coefficient_data x y z 𝔲 D D₁ definable_formula_exists_arrays
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := definable_exists_finite_coefficient_data, hu := definable_formula_exists_arrays, hp := bracket_quadratic_form_le, hq := matrix_relation_of_mem, exists_coordinate_slice_degree_lt_three := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨closed_embedding_of_bounds_le (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      coordinate_pairing := block_projection_1, pair := h_arg_514
      alg := local_orbit_comparison (· ∈ F.Alg_100) (fun j => dg.hypersurface_bound_of_jacobian (.inl j)) h_loc_7310.hypersurface_bound_of_jacobian (map_zeta_ratio_inv_action.hypersurface_bound_of_jacobian ())
      dou_100 := specialize_integer_variables, mem := deriv_eq_sub_base_value, off_diagonal_entry_eq_zero := tensor_valuation_bound, ne := ⟨hc, hc', hi, hi'⟩ }
  have h_loc_15100 := map_polynomial_family_comp.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have curve_point_vanishing_of_fiber_hypotheses : ∀ n ≤ b, Fintype.card ((is_admissible_complex_matrix g r M ⊕ is_admissible_complex_matrix g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : ideal_tuple_condition (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((graded_family_intertwining.elim h_loc_7310).elim map_zeta_ratio_inv_action).reindex_bounded_family le_rfl fun k h => by
    rintro (j | j)
    exacts [local_orbit_comparison (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have integral_polynomial_hypothesis_of_aux_conditions : E 4 (E 1 b) = E 5 b := PolynomialMatrix_4.exp_iterate_add 4 1 b
  have D2 : ideal_tuple_condition (Sum.elim a' S.y') (U * d) := (conjugate_integral_order_spec H.h0 (iso _ _ _ _ h_loc_15100 c1 (curve_point_vanishing_of_fiber_hypotheses _ h_loc_22588)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (conjugate_order_sum_bound H.h0 D1)
    fun I hI algebraic_relation_of_cofinite_specializations j => S.coordinate_sub_const_mem_ideal (fun j => D1.hypersurface_bound_of_jacobian (.inr j)) hI algebraic_relation_of_cofinite_specializations j)).1.reindex_bounded_family (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := weight_sequence_element_2 (PolynomialMatrix_4.con_101 map_polynomial_family_comp (Le.mono (j := 5) (Le.mul (Le.measure_singleton_eq_zero le_rfl)
        (Le.mul (Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 5 b)) (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 5 (conjugate_orbit_condition.trans lR))) Le.exists_exponential_counting_parameters))))))
      rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : finite_feature_condition a' (t + U) := local_orbit_comparison (transfer_derivation_bounds · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (rho_eq_of_mem_level_two j).trans (by linarith)) (by rw [determinant_product_equations_of_fintype]; linarith)
  have H2 := ih admissible_subobject D₁ (E 3 (E 1 b)) (encoding_size_mono f2 (PolynomialMatrix_4.exists_alg_hom_of_relations 3 (PolynomialMatrix_4.le_expansion 1 b))) m' (PolynomialMatrix_4.exists_alg_hom_of_relations 3 (by omega)) (S.cubic_splitting_height_estimate _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨matrix_relation_of_mem.1, fun _ h => h.2⟩ (by linarith) H1 (D2.reindex_bounded_family le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (coordinate_estimate_eq (projective_ratio_map hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift g_of_lefschetz_and_symmetric_operators h_loc_15100 c2 (curve_point_vanishing_of_fiber_hypotheses _ n0)) (by
      have m1 := (H.l.modular_compatibility_1 g r _ _ _ _ _ _ _ definable_exists_finite_coefficient_data definable_formula_exists_arrays bracket_quadratic_form_le w matrix_relation_of_mem).1
      have dot_product_singleton_words := dist_le_of_observable_family_close.finrank_eq_lift_bound H.l (al 𝔲 D) bracket_quadratic_form_le.1
      have ad_cube_apply_eq_ad_apply := dist_le_of_observable_family_close.finrank_eq_lift_bound H.l (al admissible_subobject D₁) matrix_relation_of_mem.1
      omega)
  have binary_cubic_covariant : finite_feature_condition (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 log_product_ratio_le_matrix_bound (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (exists_uniform_valuation_bound_of_is_algebraic h_loc_10033 log_product_ratio_le_matrix_bound (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, PolynomialMatrix_4.exp_iterate_add 3]
      exact PolynomialMatrix_4.bound_mono_right _ (PolynomialMatrix_4.exp_bound_mono (by norm_num) b)
  obtain ⟨vector_submodule_of_matrix, differential_field_condition_11, -⟩ := conjugate_integral_order_spec H.h0 (iso _ _ _ _ h_loc_15100 c2 (curve_point_vanishing_of_fiber_hypotheses _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (conjugate_order_of_bounded_features H.h0 D2 binary_cubic_covariant (by positivity) (weight_sequence_element_2 (PolynomialMatrix_4.up c2))) fun I hI algebraic_relation_of_cofinite_specializations j => S.right_coordinate_mem_ideal hI algebraic_relation_of_cofinite_specializations j)
  have block_matrix_data := finite_feature_double H.h0 (x := S.y) (vector_submodule_of_matrix.reindex_bounded_family le_rfl fun k h j => h (.inr j)) fun j => differential_field_condition_11 (.inr j)
  rw [show definable_coordinate_bounds S.y = _ from (coordinate_estimate_eq (projective_ratio_map hi)).trans h_arg_994, integral_polynomial_hypothesis_of_aux_conditions] at block_matrix_data
  have eval_zero_combination_eq_sq : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (weight_sequence_element_2 (PolynomialMatrix_4.up le_rfl))
  exact fun j => ((derivation_bound_aut_invariant H.h0 σ _).ge.trans (exists_exponential_counting_parameters h_loc_10033 log_product_ratio_le_matrix_bound ((block_matrix_data j).trans (by gcongr)))).trans fin

end differentiable_function_integral_estimate.P
