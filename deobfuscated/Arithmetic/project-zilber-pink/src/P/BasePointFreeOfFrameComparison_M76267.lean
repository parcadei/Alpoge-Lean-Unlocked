import P.RelationFactorialBound_M79855

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S MvPolynomial
open ArithmeticMatrix hiding FiniteRelationWitnesses
open SiegelGeometry (WittCoordinateLift FiniteRelationWitnesses power_series_order_ideal exi_130 number_field_evaluation_estimate Sig_100 relation_witness_subsets)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting is_admissible_complex_matrix analytic_index_space)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 valuation_comparison_of_relations exists_alg_hom_of_relations)
open PolynomialMethods.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem height_axioms_of_dependence_1 {q : ℚ} (h : PolynomialMethods.is_dependent_over_set R q) : PolynomialMethods.HeightAxioms R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PolynomialMethods.K.ValuedSubfields_1.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PolynomialMethods.K.ValuedSubfields_1.exi_104 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PolynomialMethods.K.ValuedSubfields_1.den p1 c' e']
theorem base_point_free_of_frame_comparison (li : intermediate_field_elimination_condition_1) : base_point_free_affine_embedding_principle := fun n D μ₀ h₀ g r B 𝔲 e R ⟨cont_diff_at_smul_fderiv_apply, transfer_invariant_valuation_predicate, uniform_bound_self_adjoint_integral_matrix, sα, h_loc_11158, _⟩ => by
  obtain ⟨h_loc_15100, sd, -⟩ : PolynomialMethods.HeightGrowthBounds B.D R := uniform_bound_self_adjoint_integral_matrix.1
  replace h_loc_15100 : ContainsSpecialLinear_1 R := h_loc_15100
  refine ⟨exists_alg_hom_of_relations 3 cont_diff_at_smul_fderiv_apply.1, exists_alg_hom_of_relations 3 (le_add_self.trans transfer_invariant_valuation_predicate), fun i p p' => log_height_monomials_le_1 (height_axioms_of_dependence_1 (h_loc_11158 i p p')) (PolynomialMatrix_4.le_expansion 3 R), fun t h A exists_preimage_of_mem_degree_zero b i => ?_⟩
  have cd : Fintype.card ((power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact valuation_comparison_of_relations h_loc_15100 (.add (.mul (.add (.measure_singleton_eq_zero transfer_invariant_valuation_predicate) (.measure_singleton_eq_zero transfer_invariant_valuation_predicate)) (.add (.measure_singleton_eq_zero transfer_invariant_valuation_predicate) (.measure_singleton_eq_zero transfer_invariant_valuation_predicate))) (.measure_singleton_eq_zero sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (h_loc_15100.E 1) cd
    ((Fintype.card_fin n).trans_le (exists_alg_hom_of_relations 1 cont_diff_at_smul_fderiv_apply.1)) (by
      rintro (p | p) j
      exacts [log_height_monomials_le_1 (height_axioms_of_dependence_1 (h_loc_11158 j p.1 p.2)) (PolynomialMatrix_4.le_expansion 1 R), log_height_monomials_le_1 (height_axioms_of_dependence_1 (sα p j)) (PolynomialMatrix_4.le_expansion 1 R)])
  generalize hP : fromRows (of fun (p : power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have complex_growth_condition : Q * P = 1 := matrix_ext_of_eval_eq fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ p, |(minpoly_eq_of_monic_irreducible ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [minpoly_eq_of_monic_irreducible, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (PolynomialSubstitution_15.mul_vec_eq_zero_of_mem_succ e (k := 1) (map_mem_generated_group ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le exists_preimage_of_mem_degree_zero
      simpa [minpoly_eq_of_monic_irreducible, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show minpoly_eq_of_monic_irreducible ℝ (1 : transform_compatible n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← complex_growth_condition, map_rational_matrix_mul_1, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (norm_sq_mul_pow_le_sum_of_squares p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := height_discrepancy_bounded (ht i p)
    rw [PolynomialMatrix_4.exp_iterate_add] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (con_101 h_loc_15100 (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.up cd)) (.measure_singleton_eq_zero le_rfl)))) exists_preimage_of_mem_degree_zero
end ArithmeticAlgebra.DirectSumDecomposition
