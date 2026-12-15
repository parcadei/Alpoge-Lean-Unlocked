import P.DifferentialWeierstrassCoordinates_M32608
import P.MatrixBoundsOfEntrywiseApprox_M51070
import P.ValuedMatrixCriterion_M03370
set_option autoImplicit false

namespace UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
open IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_6 Submodule Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds exists_section_derivative_matrix)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
theorem weierstrass_invariants_and_torsion_mem {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { charZero_of_injective_algebraMap (algebraMap base_field K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def exists_residue_hom {K : Type} [Field K] (V : ValuationSubring K) : V →+* RationalSymplecticTransport V := IsLocalRing.residue V
theorem intertwine_and_conjugate_hom {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : ReductionCompatible (exists_residue_hom V) a (derivation_residue_set V a) := ⟨h, (dif_pos h : derivation_residue_set V a = exists_residue_hom V ⟨a, h⟩).symm⟩
theorem weighted_growth_inequality {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : RationalSymplecticTransport V} (h : ReductionCompatible (exists_residue_hom V) a b) : derivation_residue_set V a = b := (intertwine_and_conjugate_hom h.1).2.symm.trans h.2

theorem valuation_transfer_of_scalar_tower {W : CompatibleLieCongruences base_field} (red : CompatibleValuationFamily W) {S σ : Type} [Field S] [Algebra base_field S] [BoundedProductRing base_field S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation base_field S S}
    (f : OrthogonalTripotentDecomposition w Δ) {A : S} {r : ℕ} {G H N : Submodule base_field S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * eval_complexity_bound Δ h ∈ H) : A * eval_complexity_bound Δ h ∈ N := by
  by_cases z : eval_complexity_bound Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : BoundedProductRing base_field base_field := weierstrass_invariants_and_torsion_mem (fg_top_iff.2 inferInstance)
  have : InseparableResidueComparison.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W red base_field S
  have e1 : ∀ᶠ p in InseparableResidueComparison, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩, ⟨eva_104, definable_exists_finite_coefficient_data⟩, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := ((e1.and shifted_commutator_sandwich_eq_zero).and (((mul_106 {A * eval_complexity_bound Δ h} (finite_singleton _)).and
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ N (fg_span_singleton (A * eval_complexity_bound Δ h)) fN).1).and ((((ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (exists_local_analytic_test f).1, (exists_local_analytic_test f).2⟩).and g_of_lefschetz_and_symmetric_operators).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (eval_complexity_bound Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := eva_104
  obtain ⟨C, c⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ σ _ D pp fr
  have J : ReductionCompatible (exists_residue_hom _) (eval_complexity_bound Δ h) (exists_section_derivative_matrix D (derivation_residue_set (W S (j + (r + 1))) ∘ h)) := ReductionCompatible.det fun a b => (intertwine_and_conjugate_hom (d a _ (dot_product_singleton_words b)).1).imp fun _ q => q.trans (d a _ (dot_product_singleton_words b)).2.symm
  have T : ReductionCompatible (exists_residue_hom _) (∏ i, h i) (∏ i, (derivation_residue_set (W S (j + (r + 1))) ∘ h) i) := ReductionCompatible.witt_filtration_finset_prod fun i => intertwine_and_conjugate_hom (dot_product_singleton_words i)
  have complex_sequence_estimate := J.mul (intertwine_and_conjugate_hom ad_cube_apply_eq_ad_apply)
  rw [mul_inv_cancel₀ z] at complex_sequence_estimate
  obtain ⟨C', c', e⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.homogeneous_relations_change_basis _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (complex_sequence_estimate.2.symm.trans (map_one _)))
  have bounded_rename_monomial_mul_var : ∀ (X : Submodule base_field S) a b, a ∈ X → ReductionCompatible (exists_residue_hom _) a b → b ∈ disjoint_average_norm_dist_bounds (W base_field (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, weighted_growth_inequality q⟩
  have x := definable_exists_finite_coefficient_data C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (bounded_rename_monomial_mul_var _ _ _ a ((intertwine_and_conjugate_hom m1).mul T)) j)
    (bounded_rename_monomial_mul_var _ _ _ b ((((intertwine_and_conjugate_hom m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (derivation_residue_set (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : RationalSymplecticTransport (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← weighted_growth_inequality ((intertwine_and_conjugate_hom m1).mul J)] at x
  exact definable_formula_exists_arrays.2.2 (bracket_quadratic_form_le.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem valuation_specialization_of_extension (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : etale_solution_closure_laws) (lim : paired_orbit_test_and_nontriviality) (res : analytic_map_differential_bound) {L S σ : Type} [Field L] [Field S] [Algebra base_field L] [Algebra base_field S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (exists_injective_matrix_extension : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : base_field, ReductionCompatible φ (algebraMap base_field L c) (algebraMap base_field S c))
    (i : σ) : valuation_coordinate_condition base_field φ i := by
  intro u E w Δ f exists_monic_division_degree_bound un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  have := weierstrass_invariants_and_torsion_mem f.fg
  have := weierstrass_invariants_and_torsion_mem f'.fg
  obtain ⟨M, weighted_polynomial_value, g_of_lefschetz_and_symmetric_operators, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, quotient_valuation_subring, -⟩ := dvd_of_frequently_pow_dvd base_field L f.fg σ O u i exists_monic_division_degree_bound
  have scheme_over_field : ∀ a b, a * b ∈ O → ∀ b' ∈ span base_field {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_iff_61 : ∀ m ∈ M, u i * m ∈ O := fun m q => coordinate_pow_mem_of_homogeneous_system finite_bound_of_analytic_condition f d exists_monic_division_degree_bound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, frobenius_semilinear_generation ⟨u, quotient_valuation_subring, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := prime_degree_bounds_map_cast_int_matrix cs weighted_polynomial_value h_iff_61
  obtain ⟨m, q, e⟩ := (hN _).1 (valuation_transfer_of_scalar_tower (A := A) (h := h) (U := res_100 φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_iff_61 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M exists_monic_division_degree_bound un exists_injective_matrix_extension lo cs hw weighted_polynomial_value
      (fun b q => one_mul b ▸ scheme_over_field 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (scheme_over_field _ _ hη.1 a p) (h_iff_61 a' p')) g_of_lefschetz_and_symmetric_operators) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U matrix_relation_complexity_bound a β h_ne_zero_720 x y => l U matrix_relation_complexity_bound a β h_ne_zero_720 (.inr ⟨frobenius_semilinear_generation ?_ matrix_relation_complexity_bound.2, frobenius_semilinear_generation y matrix_relation_complexity_bound.2⟩) m q⟩
  rwa [one_mul, pow_one]

end UniformBounds_1.RestrictedValuations.SiegelGeneratorStep

theorem UniformBounds_1.RestrictedValuations.intermediate_valuation_property_holds : UniformBounds_1.valuation_finiteness_condition := by
  intro exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd _ finite_bound_of_analytic_condition rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ exists_monic_division_degree_bound exists_injective_matrix_extension lo cs hs hy f f' M x x' ρ a w c h
  exact UniformBounds_1.RestrictedValuations.SiegelGeneratorStep.valuation_comparison_of_relations exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition rel log (UniformBounds_1.RestrictedValuations.SiegelGeneratorStep.valuation_specialization_of_extension dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition lim res exists_injective_matrix_extension lo cs _) fg exists_monic_division_degree_bound exists_injective_matrix_extension lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
