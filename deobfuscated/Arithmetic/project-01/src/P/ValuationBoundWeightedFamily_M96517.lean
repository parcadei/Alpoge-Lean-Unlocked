import P.IntegralValuationPresentation_M93984
import P.ExistsResidueSpecialization_M77096

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties_1.B
open PolynomialDerivation

theorem exists_small_kernel_vector_3.valuation_bound_weighted_family {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → is_polynomial_map N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) q = f (coefficient_eval G q) :=
  RingHom.congr_fun (show coefficient_eval (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = f.comp (coefficient_eval G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [coefficient_eval, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map]) q

theorem finite_algebra_of_coordinate_conditions : ArithmeticAtlasHypotheses → polynomial_span_condition → differential_configuration_valuation_bound → exists_common_projective_generator_model → related_homogeneous_model_bounds → paired_model_polynomial_compatibility → paired_model_coordinate_compatibility → form_valuation_extension_condition → homogeneous_valuation_tests_nonempty → homogeneous_test_iterate_bound → weighted_coordinate_iterate_norm_bound := by
  intro o wed_100 adjoin_image_eq_top_of_base_change pa zero_free_polydisc_iff_ring_bifiltration exists_factorial_unit_bound pm pu el rel_index_eq_map_mul_ker N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim exists_iterate_stable_prime_subset gt va local_congruence_of_intertwining _
  obtain ⟨u, u', wed_100⟩ := wed_100 N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, rel_index_eq_map_mul_ker⟩ := rel_index_eq_map_mul_ker N n d u u' J el
  choose T₀ f₀ sp using fun h => o.finite_field_of_ideal_conditions N n d 0 0 E _ _ (local_congruence_of_intertwining h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (local_congruence_of_intertwining none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have psi_cast_add : coefficient_eval (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings Alg_100 E p τ δ (insert (coefficient_eval (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := hy
  have shi_101 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have pro_100 : ∀ A : Subalgebra Alg_100 E, A₀ ≤ A → ∀ h, ∃ F₁ : J → is_polynomial_map N A, eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) F₁ = G h ∧ polynomial_family_bounds n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (shi_101 (h_le_4472 h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (shi_101 (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => exists_residue_specialization A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, shi_101 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, shi_101 ⟨i, rfl⟩⟩
  obtain ⟨κ, norm_sq_mul_pow_le_sum_of_squares⟩ := o.bounded Alg_100 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, definable_of_prime_presentations, exists_invariant_of_bounded_degree, int⟩ := adjoin_image_eq_top_of_base_change N n d p E R J H τ δ G x₀ base dim exists_iterate_stable_prime_subset gt va local_congruence_of_intertwining m κ y A₀ r₀ fun j α => shi_101 (h_le_4472 none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, is_term_eval_section⟩ := pa Alg_100 E L J n r m p κ τ δ y A₀ η D ω base r₀ definable_of_prime_presentations N d (Option H) G x exists_invariant_of_bounded_degree
  choose T₁ f₁ zero_free_polydisc_iff_ring_bifiltration using fun h h' => zero_free_polydisc_iff_ring_bifiltration Alg_100 E L J n r m p κ τ δ y A₀ η D ω base r₀ definable_of_prime_presentations N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (exists_invariant_of_bounded_degree h) (is_term_eval_section h) (is_term_eval_section h')
  choose T₂ f₂ exists_factorial_unit_bound using fun h => exists_factorial_unit_bound Alg_100 E L J n r m p κ τ δ y A₀ η D ω base r₀ definable_of_prime_presentations N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (exists_invariant_of_bounded_degree h) (is_term_eval_section h) (is_term_eval_section h)
  obtain ⟨T₃, f₃, pu⟩ := pu Alg_100 E L J n r m p κ τ δ y A₀ η D ω base r₀ definable_of_prime_presentations N d N' d' q e q' l S _ _ _ G' _ _ z (exists_invariant_of_bounded_degree none) (is_term_eval_section none) (is_term_eval_section none)
  obtain ⟨h_le_4594, f₄, pm⟩ := pm Alg_100 E L J n r m p κ τ δ y A₀ η D ω base r₀ definable_of_prime_presentations N d N' d' q e q' l S _ _ _ G' _ _ z (exists_invariant_of_bounded_degree none) (is_term_eval_section none) (is_term_eval_section none)
  obtain ⟨c, θ, ϑ, ν, eventually_eq_local_chart_test, iter, sta_101⟩ := wed_100 ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', eventually_eq_local_chart_test, (is_term_eval_section none).pro_100, sta_101, fun T rational_box_approximation_of_coordinates => ?_⟩
  obtain ⟨Δ, A, h_ne_zero_33, r₁, hT⟩ := (o.rings Alg_100 E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ h_le_4594))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((rational_box_approximation_of_coordinates.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, ⟨c1, c2⟩, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := hT
  have eA : A = Algebra.adjoin Alg_100 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ h_arg_12923 using pro_100 A h
  choose δ₁ hδ₁ using fun i => exists_residue_specialization A (δ i) (r₁.keep i)
  choose G₁ h_loc_16674 using fun j => lift A _ (c1 j)
  choose bilinear_indexed_matrix common_divisor_coordinates using fun g β => lift A _ (c2 g β)
  choose matrix_index_condition map_partial_sum using fun g β => lift A _ (curve_point_vanishing_of_fiber_hypotheses g β)
  choose h_arg_4447 h_loc_5319 using fun g β i j => lift A _ (integer_ring_criterion_of_saturation g β i j)
  let P₁ : Option H → CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨bilinear_indexed_matrix g, matrix_index_condition g, h_arg_4447 g⟩
  have component_mul_projection_apply : ∀ g, (P₁ g).eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) = P g := fun g => by simp only [CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, P₁, common_divisor_coordinates, map_partial_sum, h_loc_5319]
  have h_loc_19778 : eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G₁ = G' := funext h_loc_16674
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have zero_free_polydisc_iff_ring_bifiltration := fun g g' => zero_free_polydisc_iff_ring_bifiltration g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) h_loc_19778 (component_mul_projection_apply g) (component_mul_projection_apply g')
  have exists_injective_matrix_extension : ∀ g, WeightedCoordinateComparison Alg_100 u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, h_arg_12923 g, (zero_free_polydisc_iff_ring_bifiltration g g).1, (zero_free_polydisc_iff_ring_bifiltration g g).2.1, exists_factorial_unit_bound g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) h_loc_19778 (component_mul_projection_apply g) (component_mul_projection_apply g)⟩
  obtain ⟨B₁, rel_index_eq_map_mul_ker⟩ := rel_index_eq_map_mul_ker Alg_100 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (exists_injective_matrix_extension none)
  obtain ⟨B, hB⟩ := norm_sq_mul_pow_le_sum_of_squares Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) h_ne_zero_33 eA (fun U Φ sh => (o.polynomial_property_of_reduction Alg_100 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (exists_injective_matrix_extension none)
    (pu A τ₁ y₁ _ G₁ _ _ fg matrix_submodule_bound_combined (fun _ => rfl) (fun _ => rfl) (g₁ none) h_loc_19778 (component_mul_projection_apply none) (component_mul_projection_apply none) ⟨pro_100 A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg integral_base_of_positive_level (fun _ => rfl) (fun _ => rfl) (g₁ none) h_loc_19778 (component_mul_projection_apply none) (component_mul_projection_apply none)) fun φ R v maximal_valuation_difference hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [coordinate_condition_iterate, MultilinearMap.map_coord_zero _ 0 (by simp [differentiable_on_fderiv_apply])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : coefficient_eval (F₁ none) (el.φ t) * ⟨(coefficient_eval (G none) (el.φ t))⁻¹, h (shi_101 mixed_anticommutator_eq_scaled_delta)⟩ = 1 := Subtype.ext (by
        have := exists_small_kernel_vector_3.valuation_bound_weighted_family (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ psi_cast_add))
      refine exists_exponential_counting_parameters (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ mixed_anticommutator_eq_scaled_delta)
        (rel_index_eq_map_mul_ker φ t 1 ![v] R (p * ‖v‖ * R) maximal_valuation_difference (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (h_le_4472 none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (distinguished_value_2 j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, h_loc_19778, fun g => ⟨g₁ g, exists_injective_matrix_extension g, (zero_free_polydisc_iff_ring_bifiltration none g).2.2⟩, hB⟩

end ProjectiveVarieties_1.B
