import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.analytic_mv_polynomial_condition_2
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, period_endomorphism_algebra (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem coordinate_field_condition_reindex (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : IsHypersurfacePresentation Δ j) : complex_coordinate_families_condition Δ fun b => G (σ b) (j b) :=
  (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem coordinate_field_condition_reindex_sigma (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) : complex_coordinate_families_condition (Δ.reindex_sigma_of_admissible fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (coordinate_field_condition_reindex K G (exists_computable_bound K m (eq_of_pairing_eq_on_submodule K Δ fun b => J (σ b))) h (is_hypersurface_presentation_snd K Δ fun b => J (σ b)) :)
theorem definable_bounded_forall (hn : GeometricallyPrimeLinearPresentation Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ m : Δ.α → ℕ, GeometricallyPrimeLinearPresentation Δ m → DefinableFormula Δ fun b => Φ (σ b) (m b)) :
    DefinableFormula Γ fun a => ∀ m ≤ n a, Φ a m :=
  symplectic_similitude_restriction (not_adjoint_spectral_of_saturation K (definable_bounded_exists K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => not_adjoint_spectral_of_saturation K (h Δ σ m k hk))) fun _ => by simp
theorem exists_bounded_homogeneous_matrix (h : GeometricallyPrimeLinearPresentation Γ n) : GeometricallyPrimeLinearPresentation Γ fun a => n a + 1 := (prime_linear_presentation_add K h (algebraic_relation_of_cofinite_specializations 1) :)
theorem rational_box_approximation_univ (Γ : BoundedCoefficientFamily) : RationalBoxApproximation Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := symplectic_similitude_restriction (eq K (adjoint_relation_of_comparison K _) (adjoint_relation_of_comparison K _)) fun _ => by simp
theorem definable_mem_of_term (h : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : IsTerm Γ t) : DefinableFormula Γ fun a => t a ∈ Z a :=
  (pow_mul_mem_of_span_mul_le K (self_adjoint_projection_unit K Γ) h (x := fun a _ => t a) (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun _ => Unit) ht) :)
theorem compare_compatible_matrix_images (h : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : GeometricallyPrimeLinearPresentation Γ e) (ht : IsTerm Γ t) :
    DefinableFormula Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := exists_bounded_homogeneous_matrix K he
  refine definable_exists_coordinates K (analytic_relation_fraction K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := analytic_relation_fraction K (mul_le_small_rpow K m e1)
  have a := definable_formula_forall_of_reindex K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => definable_mem_of_term K (Z := fun b => Z (σ (τ b))) (pS K (exists_computable_bound K m m') h) (is_term_of_coordinate_selection K m' hc hk)
  have b := cont_diff_at_smul_fderiv_apply K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (exists_bounded_conjugate_cocharacter K hc (exists_uniform_valuation_bound_of_is_algebraic K (matrix_tuple_value K (exists_computable_bound K m (eq_of_pairing_eq_on_submodule K Δ _)) ht) (pri_104 K (is_hypersurface_presentation_snd K Δ _))))
  exact ana_103 K a (eq K (exists_uniform_valuation_bound_of_is_algebraic K (matrix_tuple_value K m ht) (mul_le_small_rpow K m e1)) b)
theorem homogeneous_system_of_integral_extension [∀ a, Fintype (J a)] (y : SelfAdjointLieProjection Γ J) (hN : GeometricallyPrimeLinearPresentation Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ t, IsTerm Δ t → DefinableFormula Δ fun b => R (σ b) (t b)) : DefinableFormula Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := analytic_relation_fraction K hN
  refine symplectic_similitude_restriction (definable_exists_coordinates K (pri_110 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine definable_exists_coordinates K (self_adjoint_lie_projection_reindex K m (pri_110 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := exists_computable_bound K m m₁
  refine definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have dot_product_singleton_words := exists_computable_bound K m1 m₂
  have row := valuation_prod_mul_det_le K (coordinate_condition_comp K (exists_computable_bound K m₁ m₂) hp) hi
  have a := definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K dot_product_singleton_words y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun h_arg_5434 σ₃ m₃ j hj =>
    eq K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K dot_product_singleton_words m₃) v) (coordinate_field_condition_reindex K G (exists_computable_bound K dot_product_singleton_words m₃) hG hj) (coordinate_condition_comp K m₃ row)) (adjoint_relation_of_comparison K _)
  refine ana_103 K a (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K dot_product_singleton_words v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun h_arg_5434 σ₃ m₃ j hj => ?_)
  have ad_cube_apply_eq_ad_apply := exists_computable_bound K dot_product_singleton_words m₃
  have w := eq_of_pairing_eq_on_submodule K h_arg_5434 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := cont_diff_at_smul_fderiv_apply K (self_adjoint_lie_projection_reindex K ad_cube_apply_eq_ad_apply v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (exists_bounded_conjugate_cocharacter K (coordinate_condition_comp K m₃ row) (is_term_of_coordinate_selection K (exists_computable_bound K (exists_computable_bound K m₂ m₃) w) hp' (bounded_bilinear_relation_complexity K (is_hypersurface_presentation_snd K h_arg_5434 _) (map_polynomial_coefficients_2 K w hj))))
  have ite_102 := map_polynomial_coefficients_2 K m₃ hi
  have c := (K.homogeneous_term_weight.1 h_arg_5434 _ _ (affine_height_le_of_pullback_vanishes K h_arg_5434) (adjoint_relation_of_comparison K h_arg_5434)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (deriv_adjoint_exponential K ite_102 hj)
  exact ana_103 K (eq K b c) (ana_103 K (hR _ _ ad_cube_apply_eq_ad_apply _ (is_term_of_coordinate_selection K m₃ row hj)) (hR _ _ ad_cube_apply_eq_ad_apply _ (is_term_of_coordinate_selection K (exists_computable_bound K m₂ m₃) hp' (bounded_bilinear_relation_complexity K ite_102 hj))))
end ProjectiveVarieties_1.E.analytic_mv_polynomial_condition_2
