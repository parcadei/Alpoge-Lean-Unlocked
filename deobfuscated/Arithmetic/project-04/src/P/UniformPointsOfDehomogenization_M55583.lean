import P.ScaleDominates_M61470
import P.ExistsUniformValuationBoundOfIsAlgebra_M90188
import P.EventuallyReduceMulSpanPow_M90873
import P.WeierstrassInvariantsAndTorsionMem_M80486
set_option autoImplicit false

namespace UniformPoints_1.ValuationApproximation.C
open IntermediateField Set Submodule Filter UniformBounds_1
open UniformBounds_1.RestrictedValuations.SiegelGeneratorStep (ReductionCompatible coordinate_pow_mem_of_homogeneous_system prime_degree_bounds_map_cast_int_matrix frobenius_semilinear_generation)
open UniformBounds_1.ParametricPolynomialCharts (weierstrass_invariants_and_torsion_mem exists_fraction_of_adjoin_eq nz combine_algebra_blocks average_norm_bound_mono)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison derivation_residue_set disjoint_average_norm_dist_bounds LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (residue_eq_zero_of_not_mem_3 residue_eq_zero_iff_lt_one residue_action_one derivation_residue_set_mul residue_sub mem_residue_image_iff_2)
open Fintype (card)
open DynamicalSetting_1 (base_field)

theorem local_bound_supermultiplicative {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [LocalAutomorphismCompatibility W W'] (U U' : Submodule K K') :
    disjoint_average_norm_dist_bounds W W' U * disjoint_average_norm_dist_bounds W W' U' ≤ disjoint_average_norm_dist_bounds W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := mem_residue_image_iff_2.1 a
  obtain ⟨g', m', w', rfl⟩ := mem_residue_image_iff_2.1 b
  rw [← derivation_residue_set_mul w w']
  exact combine_algebra_blocks (Submodule.mul_mem_mul m m')
theorem average_norm_pow_le {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [LocalAutomorphismCompatibility W W'] (U : Submodule K K') (n : ℕ) :
    disjoint_average_norm_dist_bounds W W' U ^ n ≤ disjoint_average_norm_dist_bounds W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← residue_action_one (W := W')]
    exact combine_algebra_blocks (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (local_bound_supermultiplicative W W' _ _)
theorem eventually_derivation_residue_bound {W : CompatibleLieCongruences base_field} (red : CompatibleValuationFamily W) {S : Type} [Field S] [Algebra base_field S] [BoundedProductRing base_field S] {N : Submodule base_field S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in InseparableResidueComparison, ∀ c ≠ 0, c ∈ derivation_residue_set (W S p) '' N → (∀ y ∈ T, derivation_residue_set (W S p) y * c ∈ derivation_residue_set (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ derivation_residue_set (W S p) h = c := by
  classical
  have : BoundedProductRing base_field base_field := weierstrass_invariants_and_torsion_mem (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := proj_comp_smul_add N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := fg_adjoin_and_is_transcendence_basis fN T
    filter_upwards [ih, ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2.polynomial_expression_bound_map_of_monomials red fU (P ∘ₗ LinearMap.mulLeft base_field y), ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2.polynomial_expression_bound_map_of_monomials red ((fN.map (LinearMap.mulLeft base_field y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (residue_eq_zero_of_not_mem_3 n)
    obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ : ∃ n ∈ N, n ∈ W S p ∧ derivation_residue_set (W S p) n = derivation_residue_set (W S p) y * derivation_residue_set (W S p) h := by
      obtain ⟨n, n1, polynomial_bound_by_sixth_power⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, polynomial_bound_by_sixth_power⟩
      · exact ⟨0, zero_mem _, zero_mem _, residue_eq_zero_iff_lt_one.trans ((residue_eq_zero_of_not_mem_3 o).symm.trans polynomial_bound_by_sixth_power)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) power_growth_estimate_of_le_pow)).2 (by rw [residue_sub (mul_mem my w) power_growth_estimate_of_le_pow, derivation_residue_set_mul my w, polynomial_bound_by_sixth_power, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem derivation_family_comparison {W : CompatibleLieCongruences base_field} (red : CompatibleValuationFamily W) {S σ ι τ : Type} [Field S] [Algebra base_field S] [BoundedProductRing base_field S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation base_field S S} (f : OrthogonalTripotentDecomposition w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation base_field S S} (f' : OrthogonalTripotentDecomposition (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule base_field S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (frame_residual : y ≠ 0) (my : y ∈ H)
    (le : span base_field {q} * (span base_field (insert 1 (range t)) ^ (card ι * (2 * s)) * span base_field (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : BoundedProductRing base_field base_field := weierstrass_invariants_and_torsion_mem (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in InseparableResidueComparison, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in InseparableResidueComparison, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, n1, power_growth_estimate_of_le_pow, definable_exists_finite_coefficient_data⟩ := (e0.and_eventually (e1.and ((exists_map_of_projective_relations W red base_field S).1.and (((valuation_lifting_condition_holds_1 W red S S).2 σ w Δ (exists_fraction_of_adjoin_eq f)).and
    (((valuation_lifting_condition_holds_1 W red S S).2 _ _ Δ' (exists_fraction_of_adjoin_eq f')).and (Eventually.and g_of_lefschetz_and_symmetric_operators ((nz red q0).and ((nz red frame_residual).and (eventually_derivation_residue_bound red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := bracket_quadratic_form_le
  obtain ⟨D', r', -⟩ := definable_formula_exists_arrays
  obtain ⟨C, c⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ _ _ D' pp r'
  have def_101 : ∀ A : Set S, 1 ∈ disjoint_average_norm_dist_bounds (W base_field p) (W S p) (span base_field (insert 1 A)) := fun A => by
    rw [← residue_action_one (W := W S p)]
    exact combine_algebra_blocks (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := operator_relations_of_anticommutation C (derivation_residue_set (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (def_101 (range t)) (fun i => combine_algebra_blocks (subset_span (.inr ⟨i, rfl⟩))) (def_101 (range z)) (fun i => combine_algebra_blocks (subset_span (.inr ⟨i, rfl⟩))) n1 power_growth_estimate_of_le_pow (combine_algebra_blocks (mem_span_singleton_self q)) (combine_algebra_blocks my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (average_norm_pow_le _ _ _ _) (average_norm_pow_le _ _ _ _)).trans (local_bound_supermultiplicative _ _ _ _))).trans (local_bound_supermultiplicative _ _ _ _)).trans (average_norm_bound_mono _ _ le)) hj l (eva_104 C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := definable_exists_finite_coefficient_data a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ residue_eq_zero_iff_lt_one), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem valuation_specialization_of_extension (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) : valuation_coordinate_condition := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y exists_injective_matrix_extension lo cs f exists_monic_division_degree_bound un hw exists_common_pullback_ring s0 evaluate_relation_family valuation_matrix_structure q0 frame_residual hη hG
  classical
  obtain ⟨W, red⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨d, quotient_valuation_subring, -, -, -, k⟩ := dvd_of_frequently_pow_dvd base_field L f.fg σ O u i exists_monic_division_degree_bound
  obtain ⟨complexity_functional_splitting, exists_approximation_of_norm_lt⟩ := k S φ w exists_injective_matrix_extension lo cs hw
  have := weierstrass_invariants_and_torsion_mem f.fg
  have := weierstrass_invariants_and_torsion_mem complexity_functional_splitting
  obtain ⟨Δ, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field S complexity_functional_splitting _ w exists_approximation_of_norm_lt).1
  obtain ⟨Δ', f₂, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field S complexity_functional_splitting _ _ exists_common_pullback_ring).1
  obtain ⟨M, weighted_polynomial_value, g_of_lefschetz_and_symmetric_operators, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 evaluate_relation_family (fg_span_singleton η) E f
  have h_iff_61 : ∀ m ∈ M, u i * m ∈ O := fun m q => coordinate_pow_mem_of_homogeneous_system finite_bound_of_analytic_condition f d exists_monic_division_degree_bound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => vanishing_of_opposite_linear_forms.2 ((O.valuation_le_one_iff g).2 (valuation_matrix_structure g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := prime_degree_bounds_map_cast_int_matrix cs weighted_polynomial_value h_iff_61
  have valuation_derivation_estimate_1 := hres W red L σ u s (s + 1) _ _ s0 evaluate_relation_family (fg_span_singleton η) S O i φ w M exists_monic_division_degree_bound un exists_injective_matrix_extension lo cs hw weighted_polynomial_value valuation_matrix_structure (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (h_iff_61 a' p')) g_of_lefschetz_and_symmetric_operators
  obtain ⟨h, h0, h1, h2⟩ := derivation_family_comparison red f₁ f₂ s0 fN (U := res_100 φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_iff_61 m q, (congrArg φ (Subtype.ext e)).trans e'⟩) valuation_derivation_estimate_1 q0 frame_residual
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U matrix_relation_complexity_bound n β h_ne_zero_720 x y => l U matrix_relation_complexity_bound n β h_ne_zero_720 (.inr ⟨x, frobenius_semilinear_generation y matrix_relation_complexity_bound.2⟩) m a⟩

theorem uniform_points_of_dehomogenization_2 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (hres : UniformBounds_1.analytic_map_differential_bound) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) : UniformPoints_1.C.algebraic_dependence_condition_2 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ exists_injective_matrix_extension lo cs f exists_monic_division_degree_bound un wed_100 f' μ z g c a w m m0 coordinate_bound_of_growth mu_ne_zero μ1 exists_common_pullback_ring symmetric_shear_conjugation c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap base_field k).injective
  have e : ∀ x b, b ∈ UniformPoints_1.C.derivation_residue_set φ (u i) E μ x ↔ IsTerm φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((uniform_points_of_polynomial_bounds k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((uniform_points_of_polynomial_bounds k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact reindex_complement_derivations exists_homogeneous_of_bounded_polynomial rel intermediate_valuation_condition_holds_4 (valuation_specialization_of_extension exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd finite_bound_of_analytic_condition lim hres) ε exists_injective_matrix_extension lo cs f un wed_100 f'.tb m0 coordinate_bound_of_growth mu_ne_zero μ1 exists_common_pullback_ring symmetric_shear_conjugation c0 hw hc
end UniformPoints_1.ValuationApproximation.C
