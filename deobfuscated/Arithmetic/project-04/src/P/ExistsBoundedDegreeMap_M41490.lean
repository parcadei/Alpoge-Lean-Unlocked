import P.MapSubSumZsmul_M18206
import P.WeierstrassInvariantsAndTorsionMem_M80486
set_option autoImplicit false

namespace UniformBounds_1.ValuedFieldPolynomials_1
open IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_6 Submodule Filter UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds exists_section_derivative_matrix)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)

theorem derivation_decomposition_bound {W : CompatibleLieCongruences base_field} (red : CompatibleValuationFamily W) {S σ : Type} [Field S] [Algebra base_field S] [BoundedProductRing base_field S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation base_field S S}
    (f : OrthogonalTripotentDecomposition w Δ) {A : S} {n r : ℕ} {G H N : Submodule base_field S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W w n G {r} (fun _ => H) U)
    (z : eval_complexity_bound Δ h ≠ 0) (n0 : 0 < n) (weighted_product_pos_and_bound : r % n = 1 % n) {P : MvPolynomial σ base_field} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * eval_complexity_bound Δ h ∈ H) : A * eval_complexity_bound Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → base_field, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap base_field S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * eval_complexity_bound Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap base_field S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : BoundedProductRing base_field base_field := weierstrass_invariants_and_torsion_mem (fg_top_iff.2 inferInstance)
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W red base_field S
  have e0 : ∃ᶠ p in InseparableResidueComparison, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in InseparableResidueComparison, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩, ⟨eva_104, definable_exists_finite_coefficient_data⟩, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩, number_field_polynomial_data_2, core_condition_22⟩ := (e0.and_eventually ((e1.and shifted_commutator_sandwich_eq_zero).and (((mul_106 {A * eval_complexity_bound Δ h} (finite_singleton _)).and
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ N (fg_span_singleton (A * eval_complexity_bound Δ h)) fN).1).and ((((ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (exists_local_analytic_test f).1, (exists_local_analytic_test f).2⟩).and g_of_lefschetz_and_symmetric_operators).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (eval_complexity_bound Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap base_field S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans weighted_product_pos_and_bound p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := eva_104
  obtain ⟨C, cc⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ σ _ D pp fr
  have J : ReductionCompatible (exists_residue_hom _) (eval_complexity_bound Δ h) (exists_section_derivative_matrix D (derivation_residue_set (W S p) ∘ h)) := ReductionCompatible.det fun a b => (intertwine_and_conjugate_hom (d a _ (dot_product_singleton_words b)).1).imp fun _ q => q.trans (d a _ (dot_product_singleton_words b)).2.symm
  have T : ReductionCompatible (exists_residue_hom _) (∏ i, h i) (∏ i, (derivation_residue_set (W S p) ∘ h) i) := ReductionCompatible.witt_filtration_finset_prod fun i => intertwine_and_conjugate_hom (dot_product_singleton_words i)
  have I : ReductionCompatible (exists_residue_hom _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, derivation_residue_set (W S p) (h i)⁻¹ ^ (γ i + 1)) := ReductionCompatible.witt_filtration_finset_prod fun i => (intertwine_and_conjugate_hom (number_field_polynomial_data_2 i)).pow _
  have Y : ReductionCompatible (exists_residue_hom (W S p)) (∑ α ∈ P.support, algebraMap base_field S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (RationalSymplecticTransport (W base_field p)) _ (derivation_residue_set (W base_field p) (c α)) * ∏ i, (derivation_residue_set (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := ReductionCompatible (exists_residue_hom (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => ReductionCompatible.add
      (ReductionCompatible.mul ((intertwine_and_conjugate_hom (core_condition_22 _ α.2)).imp fun _ q => q.trans (o.bounded_rename_monomial_mul_var.2 _).symm) (ReductionCompatible.witt_filtration_finset_prod fun i => (intertwine_and_conjugate_hom (dot_product_singleton_words i)).pow _))
  have complex_sequence_estimate := J.mul (intertwine_and_conjugate_hom ad_cube_apply_eq_ad_apply)
  rw [mul_inv_cancel₀ z] at complex_sequence_estimate
  obtain ⟨C', c', e⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.homogeneous_relations_change_basis _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (complex_sequence_estimate.2.symm.trans (map_one _)))
  have bounded_rename_monomial_mul_var : ∀ (X : Submodule base_field S) a b, a ∈ X → ReductionCompatible (exists_residue_hom _) a b → b ∈ disjoint_average_norm_dist_bounds (W base_field p) (W S p) X := fun X a b m q => subset_span ⟨a, m, weighted_growth_inequality q⟩
  have x := definable_exists_finite_coefficient_data C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (bounded_rename_monomial_mul_var _ _ _ a (((intertwine_and_conjugate_hom m1).mul T).pow n)) j)
    (bounded_rename_monomial_mul_var _ _ _ b ((((((intertwine_and_conjugate_hom m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := RationalSymplecticTransport (W base_field p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => derivation_residue_set (W S p) (h i)⁻¹) (fun i => by
      have := (intertwine_and_conjugate_hom (dot_product_singleton_words i)).mul (intertwine_and_conjugate_hom (number_field_polynomial_data_2 i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => derivation_residue_set (W base_field p) (c α)) hγ ((congrArg _ c1).trans (weighted_growth_inequality ReductionCompatible.tendsto_of_flat_valuation_transfer))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : RationalSymplecticTransport (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← weighted_growth_inequality ((intertwine_and_conjugate_hom m1).mul J)] at x
  exact definable_formula_exists_arrays.2.2 (bracket_quadratic_form_le.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem cartier_operator_reindex {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : CartierOperatorData p u C) : CartierOperatorData p (u ∘ ε) C := ⟨fun g => gen_eq_adjoin_of_range_eq ε (c.gen g), c.lin, monomial_formula_reindex ε c.mon⟩
theorem reindex_weighted_submodule {W : CompatibleLieCongruences base_field} {S σ σ' : Type} [Field S] [Algebra base_field S] [BoundedProductRing base_field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule base_field S} {I : Finset ℕ} {H : ℕ → Submodule base_field S} {U : Set S} (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W (w ∘ ε) n G I H U) : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W w n G I H U := by
  refine Eventually.mono g_of_lefschetz_and_symmetric_operators ?_
  intro p h _ C c
  exact h C (cartier_operator_reindex (u := derivation_residue_set (W S p) ∘ w) ε c)

theorem valuation_bound_of_differential_bound (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) : valuative_field_extension_condition := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ exists_injective_matrix_extension lo cs f exists_monic_division_degree_bound un hw f' v P A n r g η z n0 weighted_product_pos_and_bound γ hγ hg hη
  obtain ⟨W, red⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  have := weierstrass_invariants_and_torsion_mem f.fg
  have := weierstrass_invariants_and_torsion_mem f'.fg
  obtain ⟨M, weighted_polynomial_value, g_of_lefschetz_and_symmetric_operators, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, quotient_valuation_subring, -⟩ := dvd_of_frequently_pow_dvd base_field L f.fg σ O u i exists_monic_division_degree_bound
  have scheme_over_field : ∀ a b, a * b ∈ O → ∀ b' ∈ span base_field {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_iff_61 : ∀ m ∈ M, u i * m ∈ O := fun m q => coordinate_pow_mem_of_homogeneous_system finite_bound_of_analytic_condition f d exists_monic_division_degree_bound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', frobenius_semilinear_generation ⟨u, quotient_valuation_subring, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := prime_degree_bounds_map_cast_int_matrix cs weighted_polynomial_value h_iff_61
  have valuation_derivation_estimate_1 := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M exists_monic_division_degree_bound un exists_injective_matrix_extension lo cs hw weighted_polynomial_value
      (fun b q => one_mul b ▸ scheme_over_field 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (scheme_over_field _ _ hη.1 a p) (h_iff_61 a' p')) g_of_lefschetz_and_symmetric_operators
  obtain ⟨m, q, e⟩ := (hN _).1 (derivation_decomposition_bound (A := A) (h := v) (U := res_100 φ ((u i * ·) '' M)) (G := span base_field (res_100 φ (span base_field {g} : Submodule base_field L)))
    (H := span base_field (res_100 φ ((u i * ·) '' (span base_field {η} : Submodule base_field L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_iff_61 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (reindex_weighted_submodule ε valuation_derivation_estimate_1) z n0 weighted_product_pos_and_bound hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U matrix_relation_complexity_bound a β h_ne_zero_720 x y => l U matrix_relation_complexity_bound a β h_ne_zero_720 (.inr ⟨frobenius_semilinear_generation x matrix_relation_complexity_bound.2, frobenius_semilinear_generation y matrix_relation_complexity_bound.2⟩) m q⟩

theorem exists_bounded_degree_map (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (log : UniformBounds_1.polynomial_relation_condition_18) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) : UniformBounds_1.sized_presentation_condition :=
  sized_presentation_of_torsion_orbits exists_homogeneous_of_bounded_polynomial finite_bound_of_analytic_condition rel log (valuation_bound_of_differential_bound dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition lim hres)
end UniformBounds_1.ValuedFieldPolynomials_1
