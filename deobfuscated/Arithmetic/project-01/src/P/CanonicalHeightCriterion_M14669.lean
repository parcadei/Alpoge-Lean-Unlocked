import P.WeightedIrreducibilityBounds_M10298
import P.IsTranscendenceBasisSumElim_M52038
set_option autoImplicit false

noncomputable section
open Matrix
open Fintype (card)

theorem CanonicalHeights_1.P.canonical_height_criterion (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (lin : CanonicalHeights_1.intermediate_field_elimination_condition_1) (mod : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) (group_bound_of_absolute_bound : CanonicalHeights_1.dot_product_vanishing_on_add_subgroup_closure) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) :
    CanonicalHeights_1.weighted_irreducibility_automorphism_condition := by
  intro ι T D _ _ _ k R β x ξ τ m S t U cont_diff_at_smul_fderiv_apply den
  classical
  obtain ⟨L, G, eq, zero_dependent_over_transport, -⟩ := mod ι T D k R β x ξ τ m
  have frame_comp_inl := (height_estimate_of_valuation_family ι T D k R β x ξ τ m L G eq).1.2
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_lt_of_le two_pos m.le.2.2)
  have exists_invariant_of_bounded_degree : ∀ a ∈ AddSubgroup.closure S, LocalAutomorphismCompatibility k (x a) := fun a h => by
    have c := (vanishing_of_monomial_relations ι T x L eq.mem_of_coordinate_extension).2 k eq.generated_algebra_1
    induction h using AddSubgroup.closure_induction with
    | mem a h => exact (cont_diff_at_smul_fderiv_apply.2.2.1 a h).1
    | zero => exact zero_dependent_over_transport
    | add a b _ _ ha hb => exact (c a b ha hb).1
    | neg a _ ha => exact zero_sub a ▸ (c 0 a zero_dependent_over_transport ha).2
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * card ι + 1) ^ card ι := ⟨_, rfl⟩
  have wd : ∀ a ∈ BoundedLatticePairs S N, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b c => (h b c).elim (fun d => AddSubgroup.subset_closure d) fun d =>
      neg_mem_iff.1 (AddSubgroup.subset_closure d)
  obtain ⟨γ, w, b, g₀, u₀, hw, exists_local_modular_solution⟩ := PolynomialExpansion_6.valuation_comparison_of_linear_forms (fun a : BoundedLatticePairs S N => x a) fun l analytic_at_of_local_condition => by
    obtain ⟨a, ha⟩ := PolynomialExpansion_6.gen x (padic_matrix_polynomial_condition x) (fun _ => Iff.rfl) m.cont_diff_and_polynomial_of_linear_generators.minimal_relation_of_independent_eval m.cont_diff_and_polynomial_of_linear_generators.lin (l ∘ (Fintype.equivFin ι).symm) fun _ => analytic_at_of_local_condition _
    by_contra! n
    have e : ∀ (p : OrthogonalTripotentDecomposition (card ι) ι) (z : ι → Q), (fun q : (Fin (card ι) → ι) × (Fin 0 → ι) => p q.1) ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images _ z) (compare_compatible_matrix_images 0 z) = p ⬝ᵥ compare_compatible_matrix_images _ z :=
      fun p z => by simp [dotProduct, Fintype.sum_prod_type, exists_ring_model_of_product_independence, compare_compatible_matrix_images]
    refine ha ((PolynomialExpansion_6.prod_map_permuted_ratio _ _).symm.trans (den a _ _ fun a' h' => (e _ _).symm.trans
      (group_bound_of_absolute_bound ι ι T x x L L (card ι) 0 _ S eq.mem_of_coordinate_extension eq.mem_of_coordinate_extension (fun a'' h'' => ?_) a' h')))
    rw [mul_zero, zero_add, one_pow, mul_one, ← hN] at h''
    obtain ⟨j, hj⟩ := n ⟨a'', h''⟩
    exact (e _ _).trans ((PolynomialExpansion_6.prod_map_permuted_ratio _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (Fintype.equivFin ι j))
      (by rw [Function.comp_apply, Equiv.symm_apply_apply]; exact hj)))
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := lin γ (ι × ι) k (fun q => exists_ring_model_of_product_independence (w q) (x (b q))) fun s q => by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, c, c0, e⟩ := exists_invariant_of_bounded_degree _ (wd _ (b q).2)
    refine ⟨q, s c / c, div_ne_zero ((map_ne_zero s).2 c0) c0, funext fun p => ?_⟩
    have a1 : s (y p.2) = y p.2 := s.commutes ⟨_, mixed_anticommutator_eq_scaled_delta p.2⟩
    have a2 : s (w q p.1) = w q p.1 := by rcases hw q p.1 with a | a | a <;> simp [a]
    simp only [Function.comp_apply, exists_ring_model_of_product_independence, e, Pi.smul_apply, smul_eq_mul, map_mul, a1, a2]
    field_simp
  have dt : ∀ (P : ι × ι → Q) q, P ⬝ᵥ exists_ring_model_of_product_independence (w q) (x (b q)) = w q ⬝ᵥ (of fun i j => P (i, j)) *ᵥ x (b q) := fun P q => PolynomialExpansion_6.dot_singleton_coordinate P _ _
  obtain ⟨r, hr⟩ : ∃ r, F r ≠ 0 := by
    by_contra! n
    have a := (f2 fun p => g₀ p.1 p.2).1 fun q => (dt _ q).trans ((exists_local_modular_solution g₀).2 ⟨1, (one_smul _ _).symm⟩ q)
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 n), Submodule.mem_bot] at a
    exact u₀.ne_zero (Matrix.ext fun i j => congrFun a (i, j))
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι Q, g = of fun i j => F r (i, j) := ⟨_, rfl⟩
  have s0 : ∀ q, w q ⬝ᵥ g *ᵥ x (b q) = 0 := fun q => by
    rw [hg, ← dt]
    exact (f2 _).2 (Submodule.subset_span ⟨r, rfl⟩) q
  obtain ⟨c, hc⟩ := (exists_local_modular_solution g).1 s0
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hr (funext fun p => congrFun (congrFun (hg.symm.trans (hc.trans (zero_smul _ _))) p.1) p.2)
  have u : IsUnit g.det := by
    rw [hc, det_smul]
    exact (pow_ne_zero _ c0).isUnit.mul ((isUnit_iff_isUnit_det _).1 u₀)
  obtain ⟨E, hE⟩ : ∃ E : (ι → Q) ≃ₗ[Q] ι → Q, ∀ y, E y = g *ᵥ y := ⟨g.toLinearEquiv' (invertibleOfIsUnitDet g u), fun _ => rfl⟩
  refine ⟨E, fun y => ?_, ⟨ht (fun p : ι × ι => g⁻¹ p.1 p.2) + Real.log (card ι), fun y => ?_⟩, fun k₁ h₁ a ha => ?_⟩
  · have a1 := (hk ι ι y y).2.2.2.2.2.2.2 g
    have a2 : ht (fun p : ι × ι => g p.1 p.2) ≤ ht (tendsto_of_flat_valuation_transfer (F r)) := (hk _ _ _ _).2.2.2.2.2.1 fun p =>
      .inr ⟨some p, 1, IsOfFinOrder.one, by rw [hg, one_mul]; rfl⟩
    have a3 := map_ring_bifiltration_exp_mul_exp (N ^ 2 * t + U) (add_nonneg (mul_nonneg (sq_nonneg _) cont_diff_at_smul_fderiv_apply.1) (zero_le_one.trans cont_diff_at_smul_fderiv_apply.2.1)) (fun q => le_trans
      ((hk _ _ (x (b q)) _).2.2.2.2.2.1 fun p => ?_) ((cont_diff_at_smul_fderiv_apply.2.2.2 _).trans (add_le_add_left
        ((ql T _ frame_comp_inl).2.2 S N t cont_diff_at_smul_fderiv_apply.1 (fun a h => (cont_diff_at_smul_fderiv_apply.2.2.1 a h).2) _ (b q).2) _))) r
    · have le_one_sub_inv_mul := PolynomialExpansion_6.exists_exponential_counting_parameters (n := card ι) (by have := m.le.1; omega) (canonical_height_bound.2.2.1 0 R (R + 65536) (canonical_height_bound.2.1 0 R)) cont_diff_at_smul_fderiv_apply.1 cont_diff_at_smul_fderiv_apply.2.1
      rw [← hN, zero_add] at le_one_sub_inv_mul
      rw [Fintype.card_prod] at a3
      rw [hE]
      generalize exists_ring_maps_with_nilpotent_images 1 R = W at le_one_sub_inv_mul ⊢
      linarith
    · rcases hw q p.1 with a | a | a
      · exact .inl (by rw [exists_ring_model_of_product_independence, a, zero_mul])
      · exact .inr ⟨p.2, 1, IsOfFinOrder.one, by rw [exists_ring_model_of_product_independence, a]⟩
      · exact .inr ⟨p.2, -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [exists_ring_model_of_product_independence, a]⟩
  · have a1 := (hk ι ι (g *ᵥ y) y).2.2.2.2.2.2.2 g⁻¹
    rw [mulVec_mulVec, nonsing_inv_mul g u, one_mulVec] at a1
    rw [hE]
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ((map_ne_zero_iff E E.injective).2 (eq.mem_of_coordinate_extension.ne a))
    rw [hE] at hj ⊢
    refine ⟨fun i => (g *ᵥ x a) i / (g *ᵥ x a) j, fun i => h₁ _ ?_ ?_, _, hj, funext fun i => (mul_div_cancel₀ _ hj).symm⟩
    · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, d, d0, e⟩ := exists_invariant_of_bounded_degree a ha
      have a1 : ∀ i, (g *ᵥ y) i ∈ k := fun i => sum_mem fun l _ => mul_mem (by rw [hg]; exact f1 r (i, l)) (mixed_anticommutator_eq_scaled_delta l)
      show (g *ᵥ x a) i / (g *ᵥ x a) j ∈ k
      rw [e, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ d0]
      exact div_mem (a1 i) (a1 j)
    · rintro s ⟨M, hM⟩
      refine PolynomialExpansion_6.exists_independent_descent s hw s0 (fun g' h' => ?_) (fun q => hM _ (wd _ (b q).2)) (hM a ha) i j
      obtain ⟨c', e⟩ := (exists_local_modular_solution g').1 h'
      exact ⟨c' / c, by rw [e, hc, smul_smul, div_mul_cancel₀ _ c0]⟩
