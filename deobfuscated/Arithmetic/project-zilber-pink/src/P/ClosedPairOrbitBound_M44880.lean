import P.InvolutionPreservingRepresentation_M10962

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open MvPolynomial Set SiegelGeometry.CountableSubfields
open SiegelGeometry.F hiding Closed_1 matrix_domain_condition dim local_derivation_defect domain_pair_condition exists_convex_interpolation_data
open SiegelGeometry (HomogeneousEliminationData)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)

def multivariate_polynomial_condition_38 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ, ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ →
  DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily → ∀ V, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) V → (∃ c k : ℕ, ∀ S, InvolutionPreservingRepresentation is_subalgebra_orbit_image V S → ∀ d, ∀ x ∈ S, complex_polynomial_ideal_degree_condition ⊥ d (θ x) → ∃ N ≤ c * d ^ k, BoundedCoefficientFamily S N) →
    {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V S}.Finite
theorem rational_matrix_bound_of_similitude : Countable Alg_100 ∧ IsAlgClosed Alg_100 := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_subalgebra_orbit_image : Set A → Prop} {sp : A → Set A}
  {BoundedCoefficientFamily : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (m : ProjectiveImageCriterion X θ 𝒯) (s : Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ)
include p2 projection_eq_of_bracket_eq_zero m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : is_subalgebra_orbit_image S) : ∃ p ∈ S, exists_column_choice_for_det_product X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (saturation_of_divisor_data.1 (s.sub S h).1.1).1 u
  have b := ((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem mem_of_same_polynomial_relations (s2 : zilber_pink_height_bound) (mul_106 : projective_image_homogenization_principle) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, complex_polynomial_ideal_degree_condition (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, complex_polynomial_ideal_degree_condition ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.exists_bounded_eliminant_of_invariant_family p x
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := he κ _ c₀ d (map Alg_100.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (degree_condition_of_elimination g (homogeneous_coordinate_ratios c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [exists_intermediate_field_with_indep_generators, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩ := (((mul_106 _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 Alg_100 rational_matrix_bound_of_similitude.2 p x).2 c₀ c).1.le)).1 y mixed_anticommutator_eq_scaled_delta ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.1 Alg_100 rational_matrix_bound_of_similitude.2 p x).1 ⟨map_zeta_ratio_inv_action.1, ?_⟩, degree_condition_of_elimination h_le_4472 (polarization_symm (homogeneous_coordinate_ratios determinant_product_equations_of_fintype))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact map_zeta_ratio_inv_action.2 P (Ideal.subset_span ⟨b, (homogeneous_vanishing_iff_1 (homogeneous_coordinate_ratios c) a).2 w⟩) k a
variable (n1 : exists_symplectic_action_with_shift) (tr : monomial_parameter_count_condition) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture)
include n1 tr exists_bounded_integer_kernel_generators
theorem filtered_expansion_dimension_eq (z : σ ζ = ζ) (h : is_subalgebra_orbit_image S) : is_subalgebra_orbit_image (prime_degree_bounds_map_cast_int_matrix (FilteredMatrixExpansion X θ σ) S) ∧ SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (FilteredMatrixExpansion X θ σ) S) = SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 projection_eq_of_bracket_eq_zero m s rational_matrix_bound_of_similitude h
  obtain ⟨q, c, d⟩ := s.exists_independent_descent σ z p ((saturation_of_divisor_data.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have matrix_submodule_bound_combined : SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix (FilteredMatrixExpansion X θ σ) S) = SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(eq_limit_of_normalized_gap n1 (exists_bounded_integer_kernel_generators _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, matrix_submodule_bound_combined])).symm ▸ w, matrix_submodule_bound_combined⟩
  rintro y ⟨x, a, b⟩
  exact ((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.1 Alg_100 rational_matrix_bound_of_similitude.2 q c.2.1).1 (algebraic_locus_membership_transfer c b (e1.ge a))
theorem involution_representation_transfer {K : Set ℂ} (v : SiegelGeometry.F.Closed_1 X (complex_point_set θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : FilteredMatrixExpansion X θ σ p q)
    (h : InvolutionPreservingRepresentation is_subalgebra_orbit_image V (sp p)) : InvolutionPreservingRepresentation is_subalgebra_orbit_image V (sp q) := by
  have exists_subst_hom_preserving_constant : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, prime_degree_bounds_map_cast_int_matrix (FilteredMatrixExpansion X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨ist_101, ite_101⟩ := filtered_expansion_dimension_eq p2 projection_eq_of_bracket_eq_zero m s n1 tr exists_bounded_integer_kernel_generators (k ζ z) h.1.1
  rw [eq_limit_of_normalized_gap n1 (exists_bounded_integer_kernel_generators _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ ist_101).1
    ((s.least q c.2.1).2 ⟨ist_101, p, (s.least p c.1).1.2, c⟩)
    (ite_101.trans (((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨ist_101, exists_subst_hom_preserving_constant k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.exists_independent_descent _ (k' ζ z) y ((saturation_of_divisor_data.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(filtered_expansion_dimension_eq p2 projection_eq_of_bracket_eq_zero m s n1 tr exists_bounded_integer_kernel_generators (k' ζ z) t.1).1, exists_subst_hom_preserving_constant k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, conj_symm_cancel b⟩
  obtain ⟨y', b', -⟩ := s.exists_independent_descent σ (k ζ z) x' ((saturation_of_divisor_data.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, conj_symm_cancel b'⟩
theorem closed_pair_orbit_bound (a2 : complex_automorphism_orbit_laws) (o : DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : SiegelGeometry.F.Closed_1 X (complex_point_set θ E) V)
    (w : SiegelGeometry.F.Closed_1 X (complex_point_set θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, InvolutionPreservingRepresentation is_subalgebra_orbit_image V (sp p) → complex_polynomial_ideal_degree_condition E d (θ p) → ∃ N ≤ c * d ^ k, BoundedCoefficientFamily (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (exists_intermediate_field_with_indep_generators θ c₀ p c)) ∧ ¬ theta_locus_at X θ sp W p ∧ InvolutionPreservingRepresentation is_subalgebra_orbit_image V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (closed_mono_family (complex_point_set_mono θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := exists_uniform_lattice_bound_1 C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, off_diagonal_entry_eq_zero, homogeneous_relation_matrix, rfl⟩
  have x := (saturation_of_divisor_data.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.exists_independent_descent (σ i) (e i ζ z) p x
  have t := fun i => ((((projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, HomogeneousEliminationData (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (div_eq_of_homogeneous_elimination_1 (div_eq_of_homogeneous_elimination_1 (hq i).2.2 a) (polarization_symm (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (involution_representation_transfer p2 projection_eq_of_bracket_eq_zero m s n1 tr exists_bounded_integer_kernel_generators v z (e i) (hq i) homogeneous_relation_matrix) (degree_condition_of_elimination (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact off_diagonal_entry_eq_zero ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x homogeneous_relation_matrix (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨homogeneous_relation_matrix.1.1, b⟩
end

theorem polynomial_condition_of_admissible_tuple (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (a2 : complex_automorphism_orbit_laws) (s2 : zilber_pink_height_bound) (n1 : exists_symplectic_action_with_shift) (tr : monomial_parameter_count_condition) (mul_106 : projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : prime_level_subgroup_1) (p2 : BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties) (mul_vec_mem : is_admissible_complex_tuple) :
    multivariate_polynomial_condition_38 := by
  intro A κ _ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (exists_bounded_integer_kernel_generators A κ X θ 𝒯 m).1
  have finite_place_chordal_distance_properties := projection_eq_of_bracket_eq_zero _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := countable_subfield_closure_finset _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have transfer_of_algebraic_independent_images : Countable K ∧ IsAlgClosed K := ⟨countable_algebraic_closure_1 E₀, is_alg_closed_relative_closure_1 E₀⟩
  have prime_bound_of_valuation_reduction : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : SiegelGeometry.F.Closed_1 X (complex_point_set θ E₀) V := closed_mono_family (complex_point_set_mono θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have BinaryPolynomial_1 := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K transfer_of_algebraic_independent_images.2
  choose t ht using (weighted_projectors_mul_inverse K transfer_of_algebraic_independent_images.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have cartan_sum_bracket_generators : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using mem_of_same_polynomial_relations p2 projection_eq_of_bracket_eq_zero m s s2 mul_106
  refine ((finite_Iic (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    closed_pair_orbit_bound p2 projection_eq_of_bracket_eq_zero m s n1 tr exists_bounded_integer_kernel_generators a2 o (E := E w) (countable_subfield_closure_finset _) (e0 w z0) (closed_mono_family (complex_point_set_mono θ (e0 w)) v0)
      (exists_nearby_value_with_bounded_finset (closed_mono_family (complex_point_set_mono θ (e0 w)) v0) c₀ j (cartan_sum_bracket_generators w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := he _ d p x g
        (h _ a _ y mixed_anticommutator_eq_scaled_delta y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 projection_eq_of_bracket_eq_zero m s transfer_of_algebraic_independent_images a.1.1
  have x := (saturation_of_divisor_data.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((BinaryPolynomial_1 p x).2 c₀ hc).2 (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K transfer_of_algebraic_independent_images.1).1 _ (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, exists_alg_equiv_of_fixed_values, -⟩ := s.exists_independent_descent σ (σ1 ζ (prime_bound_of_valuation_reduction z0)) p x
  have lq : exists_column_choice_for_det_product X θ K q = S := (((finite_place_chordal_distance_properties.2.2 σ (σ1 ζ (prime_bound_of_valuation_reduction z0))).2 p q exists_alg_equiv_of_fixed_values).2 K σ1).1.trans e1
  obtain ⟨-, x', b, exi_122, spe_100⟩ := exists_alg_equiv_of_fixed_values
  have hc' : θ q c₀ ≠ 0 := by rw [spe_100]; exact mul_ne_zero exi_122 ((map_ne_zero σ).2 hc)
  have inu_100 : exists_intermediate_field_with_indep_generators θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [exists_intermediate_field_with_indep_generators, spe_100, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ exi_122
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (finite_place_chordal_distance_properties.2.1 K transfer_of_algebraic_independent_images.2 q x').1)
  have al : ∀ c, exists_intermediate_field_with_indep_generators θ c₀ q c ∈ algebraicClosure (E (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S)) ℂ := fun c =>
    mem_algebraic_closure_of_dependent (t _)
      (fun k b => is_algebraic_of_subset (e0 _) (mem_algebraicClosure_iff.1 b)) (cartan_sum_bracket_generators _) (ht _) _ fun i => by
      have := (((BinaryPolynomial_1 q x').2 c₀ hc').2 (SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, inu_100]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (saturation_of_divisor_data.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← inu_100]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show exists_intermediate_field_with_indep_generators θ c₁ q c = exists_intermediate_field_with_indep_generators θ c₀ q c / exists_intermediate_field_with_indep_generators θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← inu_100]
    subst lq
    exact mul_vec_mem A κ X θ 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ m s K transfer_of_algebraic_independent_images.1 transfer_of_algebraic_independent_images.2 V (closed_mono_family (complex_point_set_mono θ prime_bound_of_valuation_reduction) v0) q x' (orbit_image_satisfies_domain_pair_condition n1 n finite_place_chordal_distance_properties.1 a) c₀ j hc' (inu_100 ▸ ht _)
end finite_scale_index.analytic_polynomial_data_condition_1
