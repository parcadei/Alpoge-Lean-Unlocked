import P.EtaleSolutionProductRatio_M43977
import P.EventuallyReduceMulSpanPow_M90873
import P.WeierstrassInvariantsAndTorsionMem_M75435
import P.ExistsMaximalIdealOfValuation_M21504
import P.FgAdjoinAndIsTranscendenceBasis_M00686
set_option autoImplicit false

namespace UniformBounds_1.ValuedPolynomialExtensions_2
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (derivation_residue_eq_residue residue_action_one)
open UniformBounds_1.ParametricPolynomialCharts (weierstrass_invariants_and_torsion_mem exists_fraction_of_adjoin_eq nz combine_algebra_blocks)
open DynamicalSetting_1 (base_field)

theorem residue_map_monomial_mul {K σ : Type} [Field K] [Fintype σ] {W : ValuationSubring K} {a ν : K} {Z : σ → K} (ha : a ∈ W) (hν : ν ∈ W) (int_109 : ∀ i, Z i ∈ W) (s : ℕ) (α : σ → ℕ) :
    derivation_residue_set W (a ^ s * (∏ i, Z i ^ α i) * ν) = derivation_residue_set W a ^ s * (∏ i, derivation_residue_set W (Z i) ^ α i) * derivation_residue_set W ν := by
  have e := (congrArg (derivation_residue_set W) (co ⟨a, ha⟩ ⟨ν, hν⟩ (fun i => ⟨Z i, int_109 i⟩) s α)).symm.trans (derivation_residue_eq_residue _)
  simp only [map_mul, map_pow, map_prod, ← derivation_residue_eq_residue] at e
  exact e

theorem valuation_transfer_of_scalar_tower {W : CompatibleLieCongruences base_field} (red : CompatibleValuationFamily W) {E K σ ι : Type} [Field E] [Field K] [Algebra base_field E] [Algebra base_field K] [BoundedProductRing base_field E] [BoundedProductRing base_field K] [Algebra E K]
    [IsScalarTower base_field E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation base_field E E} {D : σ → Derivation base_field K K} (f₀ : OrthogonalTripotentDecomposition z D₀)
    (f : OrthogonalTripotentDecomposition (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (nonzero_separator_spec : ω ≠ 0) {s : ℕ} (s0 : 0 < s) {G H M : Submodule base_field K} (weighted_polynomial_value : M.FG)
    (g_of_lefschetz_and_symmetric_operators : ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : ω ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ s * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : BoundedProductRing base_field base_field := weierstrass_invariants_and_torsion_mem (fg_top_iff.2 inferInstance)
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_map_of_projective_relations W red E K
  have e0 : ∃ᶠ p in InseparableResidueComparison, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, m1, n1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := (e0.and_eventually (shifted_commutator_sandwich_eq_zero.and ((exists_map_of_projective_relations W red base_field K).1.and ((exists_map_of_projective_relations W red base_field E).1.and
    ((mul_106 _ (finite_range μ)).and ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ (fg_span (finite_range μ)) (valuation_extension_tower weighted_polynomial_value)).1.and (((valuation_lifting_condition_holds_1 W red E E).2 σ z D₀ (exists_fraction_of_adjoin_eq f₀)).and (((valuation_lifting_condition_holds_1 W red K K).2 σ _ D (exists_fraction_of_adjoin_eq f)).and
      (Eventually.and g_of_lefschetz_and_symmetric_operators ((red.mem K ω).and ((nz red nonzero_separator_spec).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨h_arg_2306, h_arg_9465, -⟩ := eva_104
  obtain ⟨D', fr', -⟩ := definable_exists_finite_coefficient_data
  obtain ⟨C₀, c₀⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ σ _ h_arg_2306 pp h_arg_9465
  obtain ⟨C, c⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (definable_formula_exists_arrays.2.2 (le_top.trans (frobenius_semilinear_generation (derivation_residue_set (W E p) ∘ z) (derivation_residue_set (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (derivation_residue_set (W K p) ω ^ s) ^ (j + 1) * derivation_residue_set (W K p) ω) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) n1) _ fun α i => ?_))))
  · rw [range_comp, ← bracket_quadratic_form_le.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, derivation_residue_eq_residue a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      derivation_residue_set (W K p) ω ^ s * (∏ i, derivation_residue_set (W K p) (algebraMap E K (z i)) ^ α i) * derivation_residue_set (W K p) (u.elim 1 μ) ∈ disjoint_average_norm_dist_bounds (W base_field p) (W K p) G := fun α l u q => by
    rw [← residue_map_monomial_mul m1 q dot_product_singleton_words]
    exact combine_algebra_blocks (hG α l u)
  have x := normal_level_polynomial_bound C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (weighted_monomial_mem (disjoint_average_norm_dist_bounds (W base_field p) (W K p) G) (derivation_residue_set (W K p) ω ^ s) (derivation_residue_set (W K p) (μ i))
    (fun i => derivation_residue_set (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← residue_action_one (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (ad_cube_apply_eq_ad_apply i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (combine_algebra_blocks (W := W base_field p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (RationalSymplecticTransport (W E p)) (RationalSymplecticTransport (W K p)) ((derivation_residue_set (W E p) ∘ z) j) = derivation_residue_set (W K p) (algebraMap E K (z j)) from o.bounded_rename_monomial_mul_var.2 _), Function.comp_apply]
  ring

theorem homogeneous_descent_of_ratio_generation (lim : UniformBounds_1.paired_orbit_test_and_nontriviality) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition := by
  intro k K _ _ _ _ complex_function_space σ _ _ z D f _ coordinate_bound_of_growth m g symmetric_shear_conjugation g_of_lefschetz_and_symmetric_operators
  classical
  let _ : Algebra base_field K := ((algebraMap k K).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, evaluate_at⟩ := transcendence_under_algebraic_extension coordinate_bound_of_growth
  obtain ⟨even_coordinate_form, relation_factorial_bound⟩ := UniformBounds_1.ValuedPolynomialExtensions_2.fg_adjoin_and_is_transcendence_basis f.tb
  have := f.fin
  have : IsScalarTower base_field (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_loc_19428 : extension_valuation_condition base_field (adjoin k (range z)) := extension_valuation_condition.trans coordinate_bound_of_growth even_coordinate_form
  have fK' : extension_valuation_condition base_field K := extension_valuation_condition.trans coordinate_bound_of_growth complex_function_space
  have := weierstrass_invariants_and_torsion_mem h_loc_19428
  have := weierstrass_invariants_and_torsion_mem fK'
  obtain ⟨Z, h_loc_13401, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis base_field Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, is_transcendence_basis_tower evaluate_at relation_factorial_bound, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field _ h_loc_19428 _ Z h_loc_13401).1
  obtain ⟨D₁, f₁, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨map_zeta_ratio_inv_action, congrFun determinant_product_equations_of_fintype⟩)]
    exact is_transcendence_basis_tower evaluate_at f.tb)).1
  have r := (rel base_field k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [determinant_product_equations_of_fintype]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (map_zeta_ratio_inv_action i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := norm_kronecker_eq_mul k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨M, weighted_polynomial_value, polynomial_size_bound_5, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span base_field (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((valuation_transfer_of_scalar_tower red f₀ f₁ (exists_polynomial_of_unit_derivative b d0) (pow_ne_zero _ symmetric_shear_conjugation) l.succ_pos weighted_polynomial_value polynomial_size_bound_5 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x homogeneous_relation_matrix => mem_valuation_submodule_iff.2 fun O o => ?_))
  have o' : DualDerivationBasis base_field O := o.exists_prime_le_of_derivative_det_not_mem
  have h1 := one_le_height z O
  have w : EtaleSolution D₁ O ((Fintype.card σ + 1) * m) (g ^ (Fintype.card σ + 1)) ((ht z O)⁻¹ ^ (Fintype.card σ + 1)) := ((r O o _ _ _).2 (g_of_lefschetz_and_symmetric_operators O o)).pow _
  have hG := (span_le (p := valuation_subspace D₁ ((l + 1) * ((Fintype.card σ + 1) * m)) (ht z O)⁻¹ base_field o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show EtaleSolution D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine prod_pow_le_of_coordinate_bounds h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (map_zeta_ratio_inv_action i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun determinant_product_equations_of_fintype i)).trans_le (log_height_le_of_comparison z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (log_height_le_of_comparison b O i))).trans (hl O o.2))
  refine (r O o _ _ _).1 ((lm O o' ((Fintype.card σ + 1) * m) 1 one_ne_zero ?_ x homogeneous_relation_matrix).mono (map_one _).le)
  rw [map_one, one_pow, one_pow, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, inv_lt_one_of_one_lt₀ h, fun y q => hG q⟩
  refine .inr ⟨fun y q => EtaleSolution.mono (hG q) (inv_le_one_of_one_le₀ h1), fun y q => (span_le (p := valuation_subspace D₁ _ 1 base_field o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u : EtaleSolution D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((log_height_le_of_comparison z O i).trans h.ge), by
    rw [show eval_complexity_bound D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u)
  rw [mul_one, mul_one, ← h, inv_one, one_pow] at v
  exact v
end UniformBounds_1.ValuedPolynomialExtensions_2
