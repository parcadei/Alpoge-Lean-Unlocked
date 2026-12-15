import P.FieldHeightConstantLeSum_M42450
import P.PolynomialExpressionBoundMapOfMonomial_M33266
import P.ExistsUniformPolynomialExponent_M88060
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.R.induced_specialization
open Matrix Filter Topology finite_scale_index finite_scale_index.H finite_scale_index.Z finite_scale_index.Z.Ari_100 finite_scale_index.Z.PolynomialExpressionBound IntermediateField NumberField
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant ht definable_coordinate_bounds DifferentialHeightData FiniteVariableFamily matrix_subspace_map_condition preserves_tagged_data RationalAndLocalMatrixData)
open Module (finrank)
open PolynomialMethods (A is_dependent_over_set)
open PolynomialMethods.Z (exists_uniform_valuation_bound_of_is_algebraic scale_add)

theorem polynomial_specialization_of_integral_hypotheses (hc : ArithmeticAlgebra.field_height_constant_le_sum) (wt : FiniteVariableFamily) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : ∀ (K : Equ_100) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → DifferentialHeightData K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → preserves_tagged_data O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : Equ_100) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      field_height_constant k ≤ field_height_constant K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI exists_extension_matrix_data : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ RationalAndLocalMatrixData K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => differential_height_data_mono wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, exists_extension_matrix_data, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (differential_height_nonneg hQ)

attribute [local irreducible] A
theorem graded_analytic_matrix_bound (wt : FiniteVariableFamily) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (r2 : prime_dvd_discr_of_nontrivial_action) (ga : number_field_prime_condition_16) (fl : PolynomialMethods.K.power_series_valuation_hypothesis) (fr : PolynomialMethods.Z.level_membership_of_coordinate_closeness) (bounded_polynomial_projection : ArithmeticAlgebra.field_height_constant_le_sum) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} (B : PolynomialMethods.ContainsSpecialLinear_1 b) (BranchedFiberData : PolynomialMethods.Z.BoundedSignedLevelModel C b M 𝒜) {y} {k : Equ_100} [NumberField k] {t : ℝ}
    (I : C.GeneratedFunctionAlgebra k y) (reduction_of_canonical_height_hypotheses : DifferentialHeightData k (CoprimeTripleSequence C y) t) {x} (m : x ∈ D.X) (p : SiegelGeometry.HomogeneousEliminationData (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : Equ_100) (_ : NumberField k'),
      (∀ c₀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, is_dependent_over_set b z → z ∈ k') ∧
        field_height_constant k' + finrank ℚ k' ≤ A 32 b * (field_height_constant k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := BranchedFiberData.lv.1
  have lie_word_functional_list := prime_power_modulus_comparison L
  have hN := fr D C b M a 𝒜 B BranchedFiberData
  have z := BranchedFiberData.sz.1
  obtain ⟨Δ, h_cont_13, hΔ⟩ := level_coset_representative_exists D L.1
  replace h_cont_13 : Δ.card ≤ A 31 b := h_cont_13.trans (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 30) B (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 29) B (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)))
    (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (by omega)))
  have hc := polynomial_specialization_of_integral_hypotheses bounded_polynomial_projection wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, bounded_bilinear_relation_complexity, -, hP⟩, polynomial_index_of_pair, e, -, singleton_height_bound_iff⟩ := fl b {z | is_dependent_over_set b z} B fun _ => id
  rw [← e] at singleton_height_bound_iff
  haveI := adjoin.finiteDimensional (polynomial_index_of_pair.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace singleton_height_bound_iff : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := PolynomialMethods.NumberFieldPolynomials_5.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le singleton_height_bound_iff.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (PolynomialMethods.NumberFieldPolynomials_5.up bounded_bilinear_relation_complexity)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have eventually_zero_of_wronskian_eq_zero := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have eta_100 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, map_zeta_ratio_inv_action, d1, evr_100⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ eventually_zero_of_wronskian_eq_zero)
    fun O q σ τ qp v successor_submodule_condition _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v successor_submodule_condition ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have cont_diff_at_smul_fderiv_apply : ∀ z : ℂ, is_dependent_over_set b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (map_zeta_ratio_inv_action ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((def_100 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ x (arithmeticAction_1 γ x) ∧ ∀ c₀ j, σ (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) j := fun σ s => by
    have blo_106 := s _ (cont_diff_at_smul_fderiv_apply _ BranchedFiberData.sz.2.1)
    have unit_equation_ratio_height_le := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := exists_frame_representative C L.1 lie_word_functional_list unit_equation_ratio_height_le blo_106 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (ratio_eq_of_homogeneous_elimination_1 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 lie_word_functional_list blo_106).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L unit_equation_ratio_height_le blo_106 a1 a2⟩
  obtain ⟨k₂, exists_extension_matrix_data, exists_square_decomposition_of_quartic, determinant_product_equations_of_fintype, d2, blm_100⟩ := hc k₁ _ (fun j : _ × _ => weight_pairing_of_twisted_conjugacy C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => weight_pairing_of_twisted_conjugacy C M 𝒜 j.1 (arithmeticAction_1 δ x) j.2) _ _ _ (Finset.card_image_le.trans h_cont_13)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← weight_pairing_invariant C L d3 (rescaled_vector_mem d2 m), ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right])
    (differential_height_of_cover wt (((wt k).2.2.2 k₁ _ t 0 l1).1 reduction_of_canonical_height_hypotheses) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v successor_submodule_condition al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := valuation_le_of_norm_identity O ((C.base M L.1 lie_word_functional_list).1.model.ne x m)
      have polynomial_size_bound_5 := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (valuation_eq_one_of_dvd O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, matrix_submodule_bound_combined⟩ => h' (.inl ⟨t, by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using t1, (right_coordinate_ne_zero p t).1 t2,
          by simpa only [ratio_eq_of_homogeneous_elimination_1 p] using matrix_submodule_bound_combined⟩)) s1 ((eq_zero_of_all_conjugates_killed j s).2 s1) fun i => ⟨s2 i, by
            rw [← filtered_expansion_entries j, show τ (exists_intermediate_field_with_indep_generators (C.θ M) s x i) = σ (exists_intermediate_field_with_indep_generators (C.θ M) s x i) from e (s, .inl i)]
            exact successor_submodule_condition _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (weight_pairing_invariant C L polynomial_size_bound_5 m i.1) i.2)
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have opposite_eigenvalues_mul_eq_one : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) first_variable_not_mem_ideal
  refine ⟨k₂, exists_extension_matrix_data, fun c₀ j => determinant_product_equations_of_fintype (c₀, j), fun z h => exists_square_decomposition_of_quartic (cont_diff_at_smul_fderiv_apply z h), (polynomial_expression_bound_map_of_monomials zero_le_two first_variable_not_mem_ideal (eta_100 _) first_variable_not_mem_ideal (eta_100 _) (field_height_constant_nonneg_2 k) (differential_height_nonneg reduction_of_canonical_height_hypotheses) (abs_norm_eq_prime k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 evr_100 blm_100).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (field_height_constant_nonneg_2 k) (differential_height_nonneg reduction_of_canonical_height_hypotheses)) (sq_nonneg _)))⟩
  have a1 := opposite_eigenvalues_mul_eq_one singleton_height_bound_iff
  have a2 := opposite_eigenvalues_mul_eq_one (PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (exists_uniform_valuation_bound_of_is_algebraic le_rfl (le_add_right (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))).trans_eq (scale_add 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at first_variable_not_mem_ideal a1 a2 a3 ⊢
  nlinarith [pow_nonneg first_variable_not_mem_ideal 2, pow_nonneg first_variable_not_mem_ideal 3, pow_nonneg first_variable_not_mem_ideal 4, pow_nonneg first_variable_not_mem_ideal 5]
end ArithmeticMatrix.R.induced_specialization
