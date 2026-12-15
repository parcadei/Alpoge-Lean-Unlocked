import P.ReindexSigmaOfAdmissible_M07028

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open ArithmeticMatrix finite_scale_index ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMethods (ContainsSpecialLinear_1 GradedFractionGenerators mem_succ_of_bounded_iteration)
open PolynomialMatrix_4 (E)
attribute [local irreducible] PolynomialMatrix_4.E

theorem polynomial_relation_of_bounded_coefficients (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (l1 : analytic_regularity_hypothesis_3) (group_action_of_lie_data : polynomial_analytic_regularity) (pt : ThetaDivisionTower) (exists_extension_of_basis_agreement : uniform_polynomial_growth_condition) (all : differentiable_function_integral_estimate.square_corner_polynomial_condition) {Φ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (transfer_invariant_valuation_predicate : GradedFractionGenerators Φ) (fac : valuation_frame_condition_3 Φ S)
    (finite_set_condition_of_polynomial : number_field_degree_condition Φ S) (deg : intermediate_field_condition_11 Φ S) (arithmetic_relation_of_height_hypotheses : arithmetic_analytic_bound_of_theta_frame Φ S) (arithmetic_degree_reduction : number_field_polynomial_bound_condition_1 Φ S) : square_corner_polynomial_hypothesis_1 (mem_succ_of_bounded_iteration (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration Φ))) S := by
  intro g M lv a _ R exists_common_period_mod_ideal
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := graded_generators_iterate transfer_invariant_valuation_predicate
  have g2 := graded_generators_derivation_prod g1
  have exi_138 := (differentiable_function_integral_estimate.P.contains_special_linear_and_level_le lv exists_common_period_mod_ideal.1.1).1
  have lF := fun x => (lt_growth_function transfer_invariant_valuation_predicate x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have h_loc_12532 : R ≤ b := (lF R).trans hb.ge
  have map_polynomial_family_comp : ContainsSpecialLinear_1 b := exi_138.trans h_loc_12532
  have antilinear_part_eq : E 1 b ≤ Φ b := special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate map_polynomial_family_comp le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration Φ) (Φ b) := ⟨_, rfl⟩
  have eval_eq_zero_of_aeval_eq_zero_of_indep : Φ b ≤ c := (lt_growth_function g2 _).le.trans hc.ge
  have cc := ((lF b).trans eval_eq_zero_of_aeval_eq_zero_of_indep).trans (lt_growth_function g1 c).le
  have fb := representation_bound_mono_1 exists_common_period_mod_ideal h_loc_12532
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, differentiable_function_integral_estimate.FiniteMatrixPresentation x 𝒢 → x ≤ y → differentiable_function_integral_estimate.FiniteMatrixPresentation y 𝒢 :=
    fun h l P u => ⟨differentiable_function_integral_estimate.P.closed_embedding_of_bounds_le (h P u).1 l l, (h P u).2⟩
  have p := exists_extension_of_basis_agreement Φ f.map_aeval_eq_zero_of_ker_le _ c transfer_invariant_valuation_predicate (map_polynomial_family_comp.trans (lF b)) eval_eq_zero_of_aeval_eq_zero_of_indep (cn b fb) (hc ▸ pt Φ f.map_aeval_eq_zero_of_ker_le _ transfer_invariant_valuation_predicate (map_polynomial_family_comp.trans (lF b)) (cn b fb) (arithmetic_degree_reduction g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, power_growth_estimate_of_le_pow⟩ := arithmetic_relation_of_height_hypotheses g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(differentiable_function_integral_estimate.P.conjugate_integral_order_spec h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) eval_eq_zero_of_aeval_eq_zero_of_indep), power_growth_estimate_of_le_pow⟩)
    fun R' l => (finite_set_condition_of_polynomial g M (lv.mono (by norm_num) le_rfl) a f R' (representation_bound_mono_1 fb ((lF b).trans l))).1
  have local_congruence_of_intertwining : ∀ Z N N', N ≤ N' → f.map_aeval_eq_zero_of_ker_le.BoundedCoefficientFamily Z N → f.map_aeval_eq_zero_of_ker_le.BoundedCoefficientFamily Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨is_admissible_matrix.homogeneous_bound_prod_pow v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R exists_common_period_mod_ideal
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec map_polynomial_family_comp ((cn R exists_common_period_mod_ideal).1.trans hb.ge) cc (local_congruence_of_intertwining _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (group_action_of_lie_data g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) local_congruence_of_intertwining (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans u, mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩) fun μ m 𝒢 u => p μ (m.trans antilinear_part_eq) 𝒢 (pu u antilinear_part_eq)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans h_loc_12532) 𝒢 (pu h𝒢 h_loc_12532) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(differentiable_function_integral_estimate.P.conjugate_integral_order_spec h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, mem_succ_of_bounded_iteration Φ y ≤ PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration Φ) y := fun y => iterate_le_successor_bound (m := 99) transfer_invariant_valuation_predicate (by omega)
  have v0 : ∀ y, Φ y ≤ PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration Φ) y := fun y => iterate_le_successor_bound (m := 1) transfer_invariant_valuation_predicate (by omega)
  have w := special_linear_of_iterate (k := 3) g2 (map_polynomial_family_comp.trans cc) ((v1 c).trans (map_le_succ_iterate g2 (hc.le.trans (map_le_succ_iterate g2 ((v0 b).trans (map_le_succ_iterate (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (iterate_le_iterate_of_le_1 (n := 99) g2 (by norm_num) R)
end ArithmeticAlgebra
