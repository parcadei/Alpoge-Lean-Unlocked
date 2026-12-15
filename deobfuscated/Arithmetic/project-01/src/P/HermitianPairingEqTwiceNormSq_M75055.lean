import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.constraint_indicator_product
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

theorem residue_eval_of_small_pderiv {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, period_endomorphism_algebra (V a)] [∀ a, period_endomorphism_algebra (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem bounded_comparison_of_total_degree (m : DifferentialLieComparison Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : IsHypersurfacePresentation Δ j) : complex_coordinate_families_condition Δ fun z => G (σ z) (j z) :=
  (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : SelfAdjointLieProjection Γ V)
include t
theorem hermitian_pairing_eq_twice_norm_sq {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ z, V (σ z), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun z => Φ (σ z) (i z)) : DefinableFormula Γ fun a => ∃ i, Φ a i :=
  exists_extension_of_transcendence_basis K t (P := fun z => Φ z.1 z.2) (h _ _ (eq_of_pairing_eq_on_submodule K Γ V) _ (is_hypersurface_presentation_snd K Γ V))
theorem is_term_sum {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ z, V (σ z), IsHypersurfacePresentation Δ i → IsTerm Δ fun z => F (σ z) (i z)) : IsTerm Γ fun a => ∑ i, F a i :=
  cont_diff_at_smul_fderiv_apply K t (F := fun z => F z.1 z.2) (h _ _ (eq_of_pairing_eq_on_submodule K Γ V) _ (is_hypersurface_presentation_snd K Γ V))
theorem rational_box_approximation_singleton {y : ∀ a, V a → ℂ} (h : complex_coordinate_condition Γ y) : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  definable_formula_or_1 K (eq K (relation_term_value K Γ) (adjoint_relation_of_comparison K _)) (hermitian_pairing_eq_twice_norm_sq K (self_adjoint_lie_projection_reindex K (stable_under_fiber_extension K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (is_term_of_coordinate_selection K (exists_computable_bound K (stable_under_fiber_extension K Γ fun _ => Unit) m) h hi) (matrix_tuple_value K m (relation_term_value K Γ)))
theorem exists_bounded_coeffs_of_mem_span (int_109 : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : complex_coordinate_families_condition Γ q) : DefinableFormula Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  symplectic_similitude_restriction (definable_formula_forall_complex_family K (self_adjoint_projection_unit K Γ) (res_100 K ((K.cont_diff_and_polynomial_of_linear_generators Γ V t).2 q h).2.1 int_109)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem computable_pred_eq (h : complex_coordinate_families_condition Γ q) (h' : complex_coordinate_families_condition Γ f) : DefinableFormula Γ fun a => q a = f a := symplectic_similitude_restriction (definable_formula_forall_complex_family K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem homogeneous_pullback_vanishing (h : complex_coordinate_families_condition Γ q) : DefinableFormula Γ fun a => q a = 0 := symplectic_similitude_restriction (definable_formula_forall_complex_family K t (eq K h.2 (adjoint_relation_of_comparison K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem definable_total_degree_le (h : complex_coordinate_families_condition Γ q) (hb : GeometricallyPrimeLinearPresentation Γ b) : DefinableFormula Γ fun a => (q a).totalDegree ≤ b a :=
  symplectic_similitude_restriction (definable_exists_coordinates K (projection_option_family K (self_adjoint_lie_projection_option K t) hb) (Φ := fun a c => q a = coefficient_ratio_formula c) fun Δ _ m c hc => computable_pred_eq K (self_adjoint_lie_projection_reindex K m t) (coordinate_components_invariant_1 K m h) (((K.cont_diff_and_polynomial_of_linear_generators Δ _ (self_adjoint_lie_projection_reindex K m t)).1 _ (mul_le_small_rpow K m hb)).2.1 c hc))
    fun a => ((K.cont_diff_and_polynomial_of_linear_generators Γ V t).1 b hb).1 a _
theorem hom (h : complex_coordinate_families_condition Γ q) (hb : GeometricallyPrimeLinearPresentation Γ b) : DefinableFormula Γ fun a => (q a).IsHomogeneous (b a) :=
  symplectic_similitude_restriction (measure_estimate_of_continuous_graph K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (is_term_sum K (self_adjoint_lie_projection_reindex K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K m' hx hi)
      (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t) (coordinate_field_condition_pderiv_1 K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t) (coordinate_components_invariant_1 K (exists_computable_bound K m m') h) hi) (coordinate_condition_comp K m' hx)))
    (exists_bounded_conjugate_cocharacter K (first_factor_relation_of_product K (mul_le_small_rpow K m hb)) (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K m t) (coordinate_components_invariant_1 K m h) hx))) fun _ => residue_eval_of_small_pderiv _ _
variable [∀ a, Fintype (J a)] (t' : SelfAdjointLieProjection Γ J) (hb : GeometricallyPrimeLinearPresentation Γ b)
include t' hb
theorem definable_of_reindexed_polynomials {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), DifferentialLieComparison Γ Δ σ →
    (complex_coordinate_families_condition (Δ.reindex_sigma_of_admissible fun z => J (σ z)) fun z => q z.1 z.2) → DefinableFormula Δ fun z => P (σ z) (q z)) : DefinableFormula Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine symplectic_similitude_restriction (definable_exists_coordinates K (pri_110 K t' (projection_option_family K (self_adjoint_lie_projection_option K t) hb)) (Φ := fun a c => P a fun j => coefficient_ratio_formula fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.cont_diff_and_polynomial_of_linear_generators Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := eq_of_pairing_eq_on_submodule K Δ fun z => J (σ z)
    exact ((K.cont_diff_and_polynomial_of_linear_generators _ _ (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t)).1 _ (mul_le_small_rpow K (exists_computable_bound K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (valuation_prod_mul_det_le K (coordinate_condition_comp K m' hc) (is_hypersurface_presentation_snd K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.cont_diff_and_polynomial_of_linear_generators Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem exists_bounded_polynomial_coefficients {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => H z.1 z.2) (int_109 : RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : complex_coordinate_families_condition Γ f) :
    DefinableFormula Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  symplectic_similitude_restriction (definable_of_reindexed_polynomials K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => ana_103 K
    (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => exists_bounded_coeffs_of_mem_span K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t) (pS K (exists_computable_bound K m m') int_109) (bounded_comparison_of_total_degree K m' hq hj))
    (measure_estimate_of_continuous_graph K (self_adjoint_lie_projection_reindex K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t) (coordinate_components_invariant_1 K (exists_computable_bound K m m') hf) hx)
      (is_term_sum K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        exists_bounded_conjugate_cocharacter K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m (exists_computable_bound K m' m'')) t) (bounded_comparison_of_total_degree K (exists_computable_bound K m' m'') hq hj) (coordinate_condition_comp K m'' hx)) (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m (exists_computable_bound K m' m'')) t) (bounded_comparison_of_total_degree K (exists_computable_bound K m (exists_computable_bound K m' m'')) hH hj) (coordinate_condition_comp K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end ProjectiveVarieties_1.E.constraint_indicator_product
