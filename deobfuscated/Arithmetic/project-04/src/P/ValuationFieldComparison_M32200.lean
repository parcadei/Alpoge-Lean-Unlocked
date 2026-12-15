import P.ExistsBoundedDegreeMap_M41490
set_option autoImplicit false

namespace UniformPoints_1.UniformValuationBounds.C
open UniformBounds_1 UniformBounds_1.ValuedFieldPolynomials_1 IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_6 Submodule Filter UniformBounds_1.RestrictedValuations.SiegelGeneratorStep
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)
theorem valuation_field_comparison_6 (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) {L S σ σ' : Type} [Field L] [Field S] [Algebra base_field L]
    [Algebra base_field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation base_field L L} {w : σ' → S} {Δ : σ' → Derivation base_field S S} (exists_injective_matrix_extension : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : base_field, ReductionCompatible φ (algebraMap base_field L c) (algebraMap base_field S c)) (f : OrthogonalTripotentDecomposition u E) (exists_monic_division_degree_bound : is_valuation_minimal base_field O u i) (un : siegel_uniformization_1 O (u i))
    (hw : ∀ j, ReductionCompatible φ (u j.1) (w (ε j))) (f' : OrthogonalTripotentDecomposition w Δ) {v : σ' → S} {P : MvPolynomial σ' base_field} {A : S} {n r : ℕ} {g η : L} (z : eval_complexity_bound Δ v ≠ 0)
    (n0 : 0 < n) (weighted_product_pos_and_bound : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : ReductionCompatible φ g ((A * ∏ i, v i) ^ n))
    (hη : ReductionCompatible φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * eval_complexity_bound Δ v)) :
    ∃ m, ReductionCompatible φ (u i * m) (A * eval_complexity_bound Δ v) ∧ ∀ U, DualDerivationBasis base_field U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ EtaleSolution E U 1 η (U.valuation β ^ r) → EtaleSolution E U 1 m (U.valuation β) := by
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
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → EtaleSolution E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U matrix_relation_complexity_bound β h_ne_zero_720 x => l U matrix_relation_complexity_bound 0 β h_ne_zero_720 (x.imp (fun x => ⟨_, x, frobenius_semilinear_generation (z0 U _ le_rfl) matrix_relation_complexity_bound.2⟩)
    fun x => ⟨frobenius_semilinear_generation (z0 U _ x.1) matrix_relation_complexity_bound.2, frobenius_semilinear_generation x.2 matrix_relation_complexity_bound.2⟩) m q⟩

end UniformPoints_1.UniformValuationBounds.C
