import P.ExistsIntermediateFieldWithIndepGenera_M54428

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
open finite_scale_index finite_scale_index.L finite_scale_index.N.monodromy_comparison_condition Matrix K
open SiegelGeometry (real_matrix_of_int)
variable {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) {w : complex_coordinate_condition D.n ℝ} {G : transform_compatible D.n ℤ}
include s
open analytic_on_complex_ball.G in
theorem prime_factors_at_chart (t : LocalConjugateCompatibility D w) (g : GermExpressionBound R G (N.A.ev w 2)) : ∃ π : Fin 5 → transform_compatible D.n ℚ, (∀ i, IteratedIdealBounds (A 60 R) (π i)) ∧
    (∀ u, cartier_operator_of_perfect_field u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.OrderedFamilyIso D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  have : ∀ i j, ScaleDominates (coordinate_row_pairing s.1) (G i j).natAbs 0 := fun i j => .valuation_lifting_of_independent_triple (g.1 i j)
  have W : ∀ u, u ∈ DifferentialHeightData D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [fixed_or_fixed_iff_ad_eigenvalue, N.A.mem_matrix_space_eval, ad_smul_of_comm_ring, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → complex_coordinate_condition D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.BoundedProjectionData ℚ (coordinate_row_pairing s.1) u 9 := ⟨hu ▸ K.exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing s.1) 9⟩
  have u1 : ∀ v, real_matrix_of_int G *ᵥ v = ∑ j, v j • cartier_operator_of_perfect_field (u j) := fun v => funext fun i => by
    simp [hu, real_matrix_of_int, cartier_operator_of_perfect_field, mulVec, dotProduct, mul_comm]
  have mem_subfield_of_algebraic_sequence : ∀ j, cartier_operator_of_perfect_field (u j) ∈ DifferentialHeightData D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.commute_or_bounded_common_multiple
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, is_dependent_over_set (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => exists_bounded_projective_scaling (coordinate_row_pairing s.1) 28
  have dot_product_singleton_words : ∀ p : Fin D.n × Fin D.n, is_dependent_over_set (A 28 R) (u p.1 p.2) := fun p => exists_bounded_projective_scaling (coordinate_row_pairing s.1) 28
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_local_modular_solution (NumberFieldPolynomials_5.exi_138 (j := 28) s.1) (o097893 (coordinate_row_pairing s.1) _ 28) m1 dot_product_singleton_words (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, ad_sum_1, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [ad_smul_of_comm_ring, smul_mulVec, smul_smul, ← mulVec_smul, ad_rat_cast_2]
        exact linear_map_comp_rat_mul_vec φ _ _
      rw [← a, ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, fixed_or_fixed_iff_ad_eigenvalue.1 (mem_subfield_of_algebraic_sequence j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at map_zeta_ratio_inv_action
  have : K.BoundedProjectionData ℚ (coordinate_row_pairing s.1) z 29 := ⟨fun q => AckermannBounds_1.is_dependent_over_set_mono_1 (determinant_product_equations_of_fintype q.1) NumberFieldPolynomials_5.iterate_bound_add.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.BoundedProjectionData ℚ (coordinate_row_pairing s.1) X 39 := ⟨hX ▸ K.exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := exists_five_rational_transforms t (X := X) (by
    rw [hX, show cartier_operator_of_perfect_field _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, mem_subfield_of_algebraic_sequence i, _, (real_ad_rat _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, real_ad_rat, ad_mul_vec_eq_neg_swap, hX, map_zeta_ratio_inv_action, neg_neg]
  have : ∀ i, K.BoundedProjectionData ℚ (coordinate_row_pairing s.1) (faithful_killing_representation i) 9 := fun i => ⟨by unfold faithful_killing_representation; exact K.exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing s.1) 9⟩
  have d : PointedDifferentialAlgebra (A 55 R) fun E : Fin 5 → transform_compatible D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (cartier_operator_of_perfect_field X) * E i = (faithful_killing_representation i : ℝ) • E i := quotient_mem_of_not_exceptional (coordinate_row_pairing s.1) 55
  replace d := ((exists_bounded_witness_and_card_bound (NumberFieldPolynomials_5.exi_138 s.1) (o097893 (coordinate_row_pairing s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => exists_intermediate_field_with_indep_generators (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
