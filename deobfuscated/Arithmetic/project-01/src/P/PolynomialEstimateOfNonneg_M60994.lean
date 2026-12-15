import P.EvenThetaRootOfUnityWitnesses_M56085
import P.SpanMulMono_M77405
import P.ValuationPrimeAndRootLtOne_M56610

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValueGroup_1
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension (eventually_map_pow_mul algebra_map_transport exists_bounded_representative_2 residue_action_one eventually_prime)
open DynamicalSetting_1 (base_field)
open UniformBounds_1.GeneratedSubfields (bounded_product_ring_of_extension cartier_bound_of_finite_generators alg_hom_eq_of_separable_pow)
theorem etale_solution_mul_uniformizer_iff {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    EtaleSolution D O m (g * π ^ q) 1 ↔ EtaleSolution D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => valuation_mul_pow_le_iff _ n g q _
theorem polynomial_estimate_of_nonneg (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) : UniformBounds_1.bounded_affine_lie_morphism_for_even_theta := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_loc_11233 tb exists_map_of_commuting_action _ _ W hW m m1 N ρ V K definable_iterate_growth_bounds hV hK
  have exists_map_of_projective_relations : ValuedFieldExtensions_3.valuation_tuple_relation.prime_power_window_extension_condition base_field := ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations
  have definable_relation_of_terms : extension_valuation_condition base_field R := h_loc_11233.trans exists_map_of_commuting_action.fg
  have _b := bounded_product_ring_of_extension h_loc_11233
  have _c := bounded_product_ring_of_extension definable_relation_of_terms
  obtain ⟨D', finite_of_separating_valuations, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field R definable_relation_of_terms (τ ⊕ κ) _ (is_transcendence_basis_tower tb exists_map_of_commuting_action.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_loc_11233 τ t tb).1
  have rel := (partial_derivative_relations base_field Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr finite_of_separating_valuations exists_map_of_commuting_action (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, subspace_discrepancy, rfl⟩ := Submodule.fg_def.1 definable_iterate_growth_bounds
  have rational_box_approximation_of_coordinates := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W Ω p) (W R p)] C j J, CartierOperatorData p (derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) (span Ω v) ^ (J - i) * disjoint_average_norm_dist_bounds _ _ (K i), C g ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, witt_linear_map, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := base_field) rational_box_approximation_of_coordinates).pow n
    have f2 := fun n => (fg_span (R := base_field) subspace_discrepancy).pow n
    have map_ring_bifiltration_exp_mul_exp := (f2 e).mul (fg_span witt_linear_map)
    obtain ⟨M, -, g_of_lefschetz_and_symmetric_operators, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul map_ring_bifiltration_exp_mul_exp) D' finite_of_separating_valuations
    have valuation_matrix_subring : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (etale_solution_mul_uniformizer_iff u.1).2 ((rel O o _ _ _).1 (by
      have o' : DualDerivationBasis base_field O := o.exists_prime_le_of_derivative_det_not_mem
      have t0 : span base_field (insert 1 (range (algebraMap Ω R ∘ t))) ≤ valuation_subspace D' 0 1 base_field o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [vanishing_of_opposite_linear_forms.2 (map_one _).le, vanishing_of_opposite_linear_forms.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span base_field v ≤ valuation_subspace D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.tendsto_of_flat_valuation_transfer O))) base_field o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((etale_solution_mul_uniformizer_iff u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have wei_121 : span base_field w ≤ valuation_subspace D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.tendsto_of_flat_valuation_transfer O))) base_field o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((etale_solution_mul_uniformizer_iff u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := mul_le_valuation_subspace (pow_le_scaled_submodule t0 (Fintype.card τ * (a + 1))) (pow_le_scaled_submodule v0 a)
      have g2 := mul_le_valuation_subspace (pow_le_scaled_submodule t0 (Fintype.card τ * r)) (mul_le_valuation_subspace (pow_le_scaled_submodule v0 e) wei_121)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.tendsto_of_flat_valuation_transfer O = 0
      · simp only [ceil_div_gap_vanishes (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, valuation_prime_and_root_lt_one _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [g_of_lefschetz_and_symmetric_operators, (exists_map_of_projective_relations W hW base_field R).1, (exists_map_of_projective_relations W hW base_field Ω).1, (ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.coefficient_property_of_finite_expansion⟩, eventually_prime,
      (eventually_ge_atTop r).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop), ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f1 (Fintype.card τ * r)) map_ring_bifiltration_exp_mul_exp).1, ((exists_map_of_projective_relations W hW base_field R).2.2.2 _ _ (f2 e) (fg_span witt_linear_map)).1, eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (Fintype.card τ * (a + 1)),
      eventually_map_pow_mul exists_map_of_projective_relations hW base_field rational_box_approximation_of_coordinates (Fintype.card τ * r), eventually_map_pow_mul exists_map_of_projective_relations hW base_field subspace_discrepancy a, eventually_map_pow_mul exists_map_of_projective_relations hW base_field subspace_discrepancy e, (exists_map_of_projective_relations W hW base_field R).2.2.1 w witt_linear_map, (exists_map_of_projective_relations W hW Ω R).2.2.1 v subspace_discrepancy,
      (exists_map_of_projective_relations W hW Ω R).2.2.1 w witt_linear_map] with p g_of_lefschetz_and_symmetric_operators def_101 ist_100 fr hp pr evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149 c1 c2 _ C j J hC hj blo_104 g hg
    obtain ⟨⟨_⟩, _, _⟩ := def_101
    obtain ⟨⟨_⟩, -⟩ := ist_100
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have complex_sequence_estimate : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at blo_104
      omega
    have e1 : derivation_residue_set (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set _ ∘ t)) := by
      rw [image_insert_eq, residue_action_one, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebra_map_transport _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine cartier_bound_of_finite_generators (k := RationalSymplecticTransport (W base_field p)) p C hC.lin (derivation_residue_set _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := g_of_lefschetz_and_symmetric_operators C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [evr_100.1, blm_100.1, def_100.1, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149.1, alg_hom_eq_of_separable_pow, e1, ← p1, ← complex_sequence_estimate]
      exact hx)
    exact subset_span ⟨x', valuation_matrix_subring x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end UniformBounds_1.ValueGroup_1
