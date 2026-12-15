import P.ArithmeticCompatibility_M13139
import P.Eval2SmulOfIsHomogeneous_M95478

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.valued_number_field_extension_property
open finite_scale_index MvPolynomial Finset
theorem _root_.AlgebraicPolynomials.arithmetic_analytic_comparison {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (wp : fib_100.theta_level_product_condition) (wz : fib_100.symplectic_action_integral_basis_condition) (st : SiegelGeometry.polynomial_degree_condition_73) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) :
    AlgebraicPolynomials.period_subspace_preimage_closed infinite_place_bounds_1 := fun g M ⟨m0, l⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := fib_100.coordinate_neighborhood.canonical_height_reduction_1 a.G.f.binary_map_property_1 st a.G.f.differential_condition_5 deriv_eq_sub_base_value com_124 exists_valuation_comparison_family x.canonical_height_criterion x.lv B.real_bound_of_theta_relations ad_cube_apply_eq_ad_apply G.field_tower_polynomial_criterion
  obtain ⟨k', w'⟩ := fib_100.PolynomialDifferential_1.exists_theta_level x.loc b m0 ad_cube_apply_eq_ad_apply
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prod_map_permuted_ratio _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 ad_cube_apply_eq_ad_apply).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction_1]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (is_admissible_matrix.local_component_lifting q.1) ∈ B.LieDirectSumDecomposition.X := fun q u => B.real_bound_of_theta_relations.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.image_kernel_factorizations q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prod_map_permuted_ratio.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, symmetric_shear_conjugation, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [is_admissible_matrix.monomial_compatibility, is_admissible_matrix.exi_110])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have shifted_commutator_sandwich_eq_zero : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting q.1) c * γ.prod fun k e => is_admissible_matrix.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have mul_106 : ∀ q ∈ B.X r, (H (B.π (is_admissible_matrix.local_component_lifting q.1)) ^ k') ^ d * eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => is_admissible_matrix.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (fib_100.exists_generators_with_coordinate_ratios B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, SiegelGeometry.number_field_evaluation_estimate M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.image_kernel_factorizations q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← eval2_smul_of_is_homogeneous hP, ← eval2_smul_of_is_homogeneous hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [PeriodDomainRepresentation.exists_generators_with_coordinate_ratios, fib_100.exists_generators_with_coordinate_ratios, PeriodDomainRepresentation.image_kernel_factorizations, fib_100.thi_100, prod_mul_distrib, shifted_commutator_sandwich_eq_zero q u, show (t fun i => B.π (is_admissible_matrix.local_component_lifting q.1) i) = is_admissible_matrix.local_component_lifting q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at mul_106
  have q0 : eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ p) Q = 0 := v (fun q => eval (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (homogeneous_prod_of_constant_degree fun _ => homogeneous_prod_of_constant_degree fun _ =>
    homogeneous_prod_of_constant_degree fun _ => isHomogeneous_X _ _).mul (homogeneous_prod_of_constant_degree fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((mul_106 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((mul_106 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (symmetric_shear_conjugation k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end ArithmeticMatrix.valued_number_field_extension_property
end
