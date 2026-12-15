import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.analytic_polynomial_hypothesis_1
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, period_endomorphism_algebra (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem exists_coordinate_slice_degree_lt_three (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : IsHypersurfacePresentation Δ j) : complex_coordinate_families_condition Δ fun b => G (σ b) (j b) :=
  (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem coordinate_field_of_presentation (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : IsHypersurfacePresentation Γ j) : complex_coordinate_families_condition Γ fun a => G a (j a) := (exists_coordinate_slice_degree_lt_three K (K.mor Γ J).1 h hj :)
theorem coordinate_field_condition_reindex (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) : complex_coordinate_families_condition (Δ.reindex_sigma_of_admissible fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (exists_coordinate_slice_degree_lt_three K (exists_computable_bound K m (eq_of_pairing_eq_on_submodule K Δ fun b => J (σ b))) h (is_hypersurface_presentation_snd K Δ fun b => J (σ b)) :)
theorem complexity_select_option (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : IsHypersurfacePresentation Γ ι) : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (exists_coordinate_slice_degree_lt_three K (eq_of_pairing_eq_on_submodule K Γ fun a => Fin (e a)) h (padic_differential_relation K (map_polynomial_coefficients_2 K (eq_of_pairing_eq_on_submodule K Γ fun a => Fin (e a)) hι) (is_hypersurface_presentation_snd K Γ fun a => Fin (e a))) :)
theorem hypersurface_presentation_inr {v : ∀ a, V a} (h : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.prime_power_move_estimate Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem rational_box_approximation_univ_1 (Γ : BoundedCoefficientFamily) : RationalBoxApproximation Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := symplectic_similitude_restriction (eq K (adjoint_relation_of_comparison K _) (adjoint_relation_of_comparison K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem exists_maximal_ideal_of_valuation (he : GeometricallyPrimeLinearPresentation Γ e) (hx : complex_coordinate_condition Γ x) : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := eq_of_pairing_eq_on_submodule K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, mul_le_small_rpow K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := stable_under_fiber_extension K (Γ.reindex_sigma_of_admissible fun a => Fin (e a) → V a) fun z => V z.1
  have dot_product_singleton_words := eq_of_pairing_eq_on_submodule K ((Γ.reindex_sigma_of_admissible fun a => Fin (e a) → V a).valuation_nat_eq_one_of_comap_eq fun z => V z.1) fun z => Fin (e z.1.1)
  have d := padic_differential_relation K (map_polynomial_coefficients_2 K (exists_computable_bound K m1 dot_product_singleton_words) (is_hypersurface_presentation_snd K Γ fun a => Fin (e a) → V a)) (is_hypersurface_presentation_snd K ((Γ.reindex_sigma_of_admissible fun a => Fin (e a) → V a).valuation_nat_eq_one_of_comap_eq fun z => V z.1) fun z => Fin (e z.1.1))
  have s := exists_injective_matrix_extension K (is_term_of_coordinate_selection K dot_product_singleton_words (torsion_valuation_of_unit_order K (Γ.reindex_sigma_of_admissible fun a => Fin (e a) → V a) fun z => V z.1) d) (is_term_of_coordinate_selection K (exists_computable_bound K (exists_computable_bound K m m1) dot_product_singleton_words) hx d)
  exact is_term_congr (thi_100 K (analytic_relation_fraction K (mul_le_small_rpow K (exists_computable_bound K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : SelfAdjointLieProjection Γ V)
include t
theorem hermitian_pairing_eq_twice_norm_sq {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, V (σ b), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun b => Φ (σ b) (i b)) : DefinableFormula Γ fun a => ∃ i, Φ a i :=
  (exists_extension_of_transcendence_basis K t (h _ _ (eq_of_pairing_eq_on_submodule K Γ V) _ (is_hypersurface_presentation_snd K Γ V)) :)
theorem dot_singleton_coordinate (hx : complex_coordinate_condition Γ x) (hy : complex_coordinate_condition Γ y) : IsTerm Γ fun a => ∑ i, x a i * y a i := (cont_diff_at_smul_fderiv_apply K t (exists_bounded_conjugate_cocharacter K hx hy) :)
theorem subring_mem_of_generators (s : RationalBoxApproximation Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) :
    DefinableFormula Γ fun a => ∀ x ∈ S a, Φ a x :=
  measure_estimate_of_continuous_graph K t fun Δ σ m x hx => res_100 K (pow_mul_mem_of_span_mul_le K (self_adjoint_lie_projection_reindex K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem frobenius_semilinear_generation (s : RationalBoxApproximation Γ S) : DefinableFormula Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  measure_estimate_of_continuous_graph K t fun Δ _ m _ hl => res_100 K (subring_mem_of_generators K (self_adjoint_lie_projection_reindex K m t) (pS K m s) fun Θ _ m' _ hx => eq K (dot_singleton_coordinate K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') t) (coordinate_condition_comp K m' hl) hx) (adjoint_relation_of_comparison K Θ))
    (valuation_eq_complexity K (self_adjoint_lie_projection_reindex K m t) hl (y := fun _ => 0) (adjoint_relation_of_comparison K _))
theorem exists_computable_phase_bound (s : RationalBoxApproximation Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : complex_coordinate_families_condition Γ f) : DefinableFormula Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  subring_mem_of_generators K t s fun Δ _ m _ hx => eq K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K m t) (coordinate_components_invariant_1 K m hf) hx) (adjoint_relation_of_comparison K Δ)
theorem polynomial_expression_bound_map_of_monomials (s : RationalBoxApproximation Γ S) (he : GeometricallyPrimeLinearPresentation Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible V) fun z => g z.1 z.2) :
    DefinableFormula Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), complex_coordinate_condition Δ x → IsHypersurfacePresentation Δ l → IsHypersurfacePresentation Δ l' →
      IsTerm Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    exists_bounded_conjugate_cocharacter K (exists_uniform_valuation_bound_of_is_algebraic K (is_term_eval_section K hx hl') (mul_le_small_rpow K m he)) (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K m t) (exists_coordinate_slice_degree_lt_three K m hg hl) hx)
  refine res_100 K (subring_mem_of_generators K t s fun Δ σ m x hx => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t) fun Θ τ m₁ l hl => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (definable_exists_coordinates K t fun Δ σ m f hf => subring_mem_of_generators K (self_adjoint_lie_projection_reindex K m t) (pS K m s) fun Θ τ m₁ x hx => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := coordinate_condition_comp K (exists_computable_bound K m₁ m₂) hx
    have hl₂ := map_polynomial_coefficients_2 K m₂ hl
    exact (eq K (k Ξ _ (exists_computable_bound K (exists_computable_bound K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (exists_computable_bound K (exists_computable_bound K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := exists_computable_bound K (exists_computable_bound K m m₁) m₂
    have hx' := coordinate_condition_comp K m₂ hx
    have hf' := coordinate_condition_comp K (exists_computable_bound K m₁ m₂) hf
    exact (eq K (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K M t) (exists_coordinate_slice_degree_lt_three K M hg hl) hx') (exists_bounded_conjugate_cocharacter K (exists_uniform_valuation_bound_of_is_algebraic K (is_term_eval_section K hx' hl) (mul_le_small_rpow K M he)) (dot_singleton_coordinate K (self_adjoint_lie_projection_reindex K M t) hf' hx')) :)
end ProjectiveVarieties_1.E.analytic_polynomial_hypothesis_1
