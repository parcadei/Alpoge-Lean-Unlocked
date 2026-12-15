import P.WeightedIrreducibilityBounds_M10298
set_option autoImplicit false

namespace CanonicalHeights_1.P.compatible_group_actions
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem auxiliary_polynomial_substitution_1 (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem trdeg_of_independent_coordinate_polynomials (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem exists_map_of_cone_preserving (h : HomogeneousEliminationData x y) : HomogeneousEliminationData (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem aeval_preserves_congruence [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem local_congruence_of_intertwining (e : ℕ) (x : ι → Q) : compare_compatible_matrix_images e (δ ∘ x) = δ ∘ compare_compatible_matrix_images e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem cartan_sum_bracket_generators (x : ι → Q) (y : κ → Q) : exists_ring_model_of_product_independence (δ ∘ x) (δ ∘ y) = δ ∘ exists_ring_model_of_product_independence x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem ranked_value_space_of_polynomial_relations [Fintype ι] (L : AdicLiftingConditions ι) (h : HomogeneousEliminationData x x') (h' : HomogeneousEliminationData y y') : HomogeneousEliminationData (exists_computable_theta_level L x y) (exists_computable_theta_level L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [exists_ring_model_of_product_independence, compare_compatible_matrix_images, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem first_factor_relation_of_product (h : HomogeneousEliminationData (exists_ring_model_of_product_independence x y) (exists_ring_model_of_product_independence x' y')) (x0 : x ≠ 0) (frame_residual : y ≠ 0) : HomogeneousEliminationData x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 frame_residual
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end CanonicalHeights_1.P.compatible_group_actions

open CanonicalHeights_1.P.compatible_group_actions in
theorem CanonicalHeights_1.P.exists_independent_descent (dyadic_quadratic_valuation_bound : CanonicalHeights_1.uniform_valuative_condition) : CanonicalHeights_1.number_field_prime_condition_16 := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := dyadic_quadratic_valuation_bound ι T D k R β x ξ τ m
  obtain ⟨L, hL, eventually_one_le_weighted_norm_sq⟩ : ∃ L : CanonicalHeights_1.AdicLiftingConditions ι, (∀ i j, L i j ∈ k) ∧ CanonicalHeights_1.HomogeneousAdditionLaw x L := by
    obtain ⟨c, arithmetic_analytic_parametrization_base_change, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem arithmetic_analytic_parametrization_base_change (q.generated_algebra_1 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => eventually_one_le_weighted_norm_sq.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, HomogeneousEliminationData (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [local_congruence_of_intertwining, aeval_preserves_congruence δ G fun i j => h _ (q.generated_algebra i j), (q.cut _ (eventually_one_le_weighted_norm_sq.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (CanonicalHeights_1.P.compatible_group_actions.trdeg_of_independent_coordinate_polynomials (auxiliary_polynomial_substitution_1 (hσ _)) (by
    have := exists_map_of_cone_preserving γ.symm.toRingHom (auxiliary_polynomial_substitution_1 (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (CanonicalHeights_1.P.compatible_group_actions.trdeg_of_independent_coordinate_polynomials (auxiliary_polynomial_substitution_1 (hρ _)) (by
    have := exists_map_of_cone_preserving γ.toRingHom (auxiliary_polynomial_substitution_1 (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (CanonicalHeights_1.P.compatible_group_actions.trdeg_of_independent_coordinate_polynomials (auxiliary_polynomial_substitution_1 (hρ _)) (first_factor_relation_of_product (y' := x (ρ a - ρ b)) (by
    have := ranked_value_space_of_polynomial_relations L (hρ a) (hρ b)
    rw [exists_computable_theta_level, local_congruence_of_intertwining, local_congruence_of_intertwining, cartan_sum_bracket_generators, aeval_preserves_congruence γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [cartan_sum_bracket_generators]
    exact CanonicalHeights_1.P.compatible_group_actions.trdeg_of_independent_coordinate_polynomials (auxiliary_polynomial_substitution_1 (exists_map_of_cone_preserving _ (eventually_one_le_weighted_norm_sq.add a b))) (CanonicalHeights_1.P.compatible_group_actions.trdeg_of_independent_coordinate_polynomials this (eventually_one_le_weighted_norm_sq.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => auxiliary_polynomial_substitution_1 (hρ a)⟩
