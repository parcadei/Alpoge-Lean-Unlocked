import P.NormKroneckerEqMul_M95326
import P.PolynomialExpressionBoundMapOfMonomial_M63904
import P.TendstoOfFlatValuationTransfer_M79011

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PolynomialLinearSpan
open MvPolynomial Set IntermediateField GT UniformBounds_1.NumberFieldValuation_1
open DynamicalSetting_1 (base_field)

theorem field_tower_polynomial_criterion (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : UniformBounds_1.GeometricReductionHypotheses K R) (fr : UniformBounds_1.IndependentTriple F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : Regular_1 D m s) (hw : ∀ i, Regular_1 D m (s * w i)) (top : adjoin K (range w) = ⊤) : IterateUpperBound δ F L := by
  have sum_vanishes_iff_on_uniqueness_sets := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := sum_vanishes_iff_on_uniqueness_sets ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial F L f _ (j ∘ z) (transcendence_under_algebraic_extension j b fr.2)).1
  have e := uniform_bound_of_auxiliary_estimates K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ exists_valuation_comparison_family
  have mem : ∀ g, Regular_1 D m g → j g ∈ UniformBounds_1.ThetaAdditionLaw D' m := fun g h => e.ge (Submodule.subset_span ⟨g, IntegralFieldExtensions_3.mem_theta_addition_of_regular h, rfl⟩)
  have eventually_eq_of_equal_invariants : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := IntegralFieldExtensions_3.norm_kronecker_eq_mul m0 ((uniform_algebra_bounds_of_dehomogenization F L f _ _ D' exists_valuation_comparison_family m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, eventually_eq_of_equal_invariants⟩,
    algebraic_of_intermediate_field_eq_top (top_le_iff.1 (sum_vanishes_iff_on_uniqueness_sets.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ eventually_eq_of_equal_invariants, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, le_one_sub_inv_mul.trans le, iterate_two_pow_le_ack⟩

theorem successor_submodule_condition (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.differential_valuation_subfield_polynomial_cond := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, h_le_3921, hδ⟩ := size
  refine ⟨_, tendsto_of_flat_valuation_transfer cG h_le_3921, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du wed_100 hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have h_le_1268 : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ Regular_1 D m g := Set.ext_iff.1 hψ
  obtain ⟨pair_eq_code_of_equality, f1⟩ := fg_of_adjoin_ratios_eq_top ht
  obtain ⟨s, hs, s0, w, hw, definable_formula_forall_of_reindex, top⟩ := gen hn.1 b pair_eq_code_of_equality (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, analytic_condition_on_extension⟩ := exists_map_of_aeval_eq_zero_iff K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', coordinate_matrix_linear_map_2, mE'⟩ := exists_ring_hom_extension_of_integral_2 (k := base_field) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 K R pair_eq_code_of_equality base_field
  have sum_vanishes_iff_on_uniqueness_sets := up j fr.1 top
  have f : (⊤ : IntermediateField base_field L).FG := sum_vanishes_iff_on_uniqueness_sets ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : IterateUpperBound (δ σ) base_field (⊤ : IntermediateField base_field L) := field_tower_polynomial_criterion exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization
    ((((topEquiv (F := base_field) (E := L)).symm : L →ₐ[base_field] (⊤ : IntermediateField base_field L)).restrictScalars K).comp j) ge
    ⟨up _ (top_equiv_finite_generation f).2 fr.1, (topEquiv (F := base_field) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have h_loc_19234 := algebraic_dependence_base_change (F := base_field) j definable_formula_forall_of_reindex
  obtain ⟨a, c, adjoin_bound_of_polynomial_relation, pulled_back_operator_condition, complex_linear_part_basis, nb⟩ := prime_quotient_substitution_relations hn.1 h_le_1268 (j ∘ w) sum_vanishes_iff_on_uniqueness_sets h_loc_19234
  refine exists_quartic_duplication_matrix j (exists_ring_model_of_product_independence.1 K base_field L R j pair_eq_code_of_equality ge fr).2.1 (fun j => {g | Regular_1 D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => mul_generator_pow O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw h_loc_19234 wed_100
    fun P₀ bounded_bilinear_relation_complexity g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un base_field (δ σ) (n + 1) h_le_1268 ∅ algebraicIndependent_empty E' (coordinate_matrix_linear_map_2.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact bounded_bilinear_relation_complexity.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, adjoin_bound_of_polynomial_relation, pulled_back_operator_condition, complex_linear_part_basis, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (analytic_condition_on_extension (y i))⟩⟩
end UniformPoints_1.PolynomialLinearSpan
