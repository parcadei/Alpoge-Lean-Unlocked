import P.ExistsMaximalIdealOfValuation_M89655
import P.PrimeIdealMatrixLift_M28844

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C.constraint_indicator_product
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 ProjectiveVarieties_1.E
attribute [local irreducible] complex_coordinate_families_condition IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection DifferentialLieComparison

variable (K : NormalLevelSubgroup) {Γ : BoundedCoefficientFamily} {V A B I : Γ.α → Type} [∀ a, period_endomorphism_algebra (V a)] [∀ a, period_endomorphism_algebra (A a)] [∀ a, period_endomorphism_algebra (B a)] [∀ a, period_endomorphism_algebra (I a)] [∀ a, Fintype (V a)]
  (t : SelfAdjointLieProjection Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem exists_monic_division_degree_bound {f : ∀ a, MvPolynomial (V a) ℂ} (hf : complex_coordinate_families_condition Γ f) (hx : complex_coordinate_condition Γ x) {w : ∀ a, V a → ℂ} (hw : complex_coordinate_condition Γ w) :
    IsTerm Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  PolynomialMatrices_5.is_term_fintype_sum K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    exists_bounded_conjugate_cocharacter K (flat_step_of_bounded_projectors K (x := fun b => x (σ b)) (self_adjoint_lie_projection_reindex K m t) (coordinate_field_condition_pderiv_1 K (self_adjoint_lie_projection_reindex K m t) (coordinate_components_invariant_1 K m hf) hi) (coordinate_condition_comp K m hx)) (is_term_of_coordinate_selection K m hw hi)

theorem coordinate_field_condition_matrix {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => V a × A a) fun z => h z.1 z.2)
    (hM : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => A a × B a) fun z => M z.1 z.2) (hE : GeometricallyPrimeLinearPresentation Γ E) (hm : GeometricallyPrimeLinearPresentation Γ m) (hx : complex_coordinate_condition Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : IsHypersurfacePresentation Γ u)
    (hu' : IsHypersurfacePresentation Γ u') (hκ : IsHypersurfacePresentation Γ κ) : IsTerm Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := exists_uniform_valuation_bound_of_is_algebraic K (is_term_eval_section K hx (hypersurface_presentation_fst_snd K hu').1) hE
  have a2 := flat_step_of_bounded_projectors K (x := x) t (analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := h) hh hu) hx
  have a3 := flat_step_of_bounded_projectors K (x := x) t (analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := M) hM (bounded_bilinear_relation_complexity K (hypersurface_presentation_fst_snd K hu').2 hκ)) hx
  exact exists_bounded_conjugate_cocharacter K (exists_bounded_conjugate_cocharacter K a1 a2) (exists_uniform_valuation_bound_of_is_algebraic K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (is_term_binary_apply : SelfAdjointLieProjection Γ A) (span_pow_le_derivation_filtration : SelfAdjointLieProjection Γ B) (combined_coordinate_index : SelfAdjointLieProjection Γ I)

include is_term_binary_apply span_pow_le_derivation_filtration in
theorem admissible_polynomial_family_estimate (s : RationalBoxApproximation Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => V a × A a) fun z => h z.1 z.2) (hM : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => A a × B a) fun z => M z.1 z.2) (hE : GeometricallyPrimeLinearPresentation Γ E) (hm : GeometricallyPrimeLinearPresentation Γ m) {u : ∀ a, V a × A a} (hu : IsHypersurfacePresentation Γ u) :
    DefinableFormula Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine definable_formula_forall_of_reindex K (pri_110 K (pri_110 K t is_term_binary_apply) span_pow_le_derivation_filtration) fun Δ σ n v wed_100 => ?_
  refine analytic_polynomial_hypothesis_1.subring_mem_of_generators K (self_adjoint_lie_projection_reindex K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := exists_computable_bound K n n'
  have k := fun u u' hu hu' => coordinate_field_condition_matrix K (self_adjoint_lie_projection_reindex K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := h) hh) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K c (G := M) hM)
    (mul_le_small_rpow K c hE) (mul_le_small_rpow K c hm) hx (u := u) (u' := u') hu hu' (map_polynomial_coefficients_2 K n' (hypersurface_presentation_fst_snd K wed_100).2 :)
  exact eq K (k _ _ (map_polynomial_coefficients_2 K c hu :) (map_polynomial_coefficients_2 K n' (hypersurface_presentation_fst_snd K wed_100).1 :)) (k _ _ (map_polynomial_coefficients_2 K n' (hypersurface_presentation_fst_snd K wed_100).1 :) (map_polynomial_coefficients_2 K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible I) fun z => g z.1 z.2) (hx : complex_coordinate_condition Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : complex_coordinate_condition Γ fun a (u : B a × V a) => w a u.1 u.2)
include span_pow_le_derivation_filtration combined_coordinate_index hg hx hw

theorem exists_product_coeff_of_bounded_degree : DefinableFormula Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine definable_formula_forall_of_reindex K span_pow_le_derivation_filtration fun Δ σ n b hb => ?_
  refine definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K n combined_coordinate_index) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := exists_computable_bound K n n'
  exact eq K (exists_monic_division_degree_bound K (self_adjoint_lie_projection_reindex K c t) (x := fun z => x (σ (τ z))) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K c (G := g) hg hj) (coordinate_condition_comp K c hx) (PolynomialMatrices_5.row K c (g := w) hw (map_polynomial_coefficients_2 K n' hb :))) (adjoint_relation_of_comparison K Θ)

theorem exi_111 : DefinableFormula Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine measure_estimate_of_continuous_graph K combined_coordinate_index fun Δ σ n c hc => res_100 K (eq K ?_ (adjoint_relation_of_comparison K Δ)) (res_100 K ?_ ?_)
  · refine PolynomialMatrices_5.is_term_fintype_sum K (self_adjoint_lie_projection_reindex K n combined_coordinate_index) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := exists_computable_bound K n n'
    exact exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K n' hc hi) (flat_step_of_bounded_projectors K (x := fun z => x (σ (τ z))) (self_adjoint_lie_projection_reindex K k t) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K k (G := g) hg hi) (coordinate_condition_comp K k hx))
  · refine definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K n span_pow_le_derivation_filtration) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (adjoint_relation_of_comparison K Θ)
    have k := exists_computable_bound K n n'
    refine PolynomialMatrices_5.is_term_fintype_sum K (self_adjoint_lie_projection_reindex K k combined_coordinate_index) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := exists_computable_bound K k n''
    exact exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K (exists_computable_bound K n' n'') hc hi) (exists_monic_division_degree_bound K (self_adjoint_lie_projection_reindex K k' t) (x := fun z => x (σ (τ (ρ z)))) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K k' (G := g) hg hi) (coordinate_condition_comp K k' hx)
      (PolynomialMatrices_5.row K k' (g := w) hw (map_polynomial_coefficients_2 K n'' hb :)))
  · exact symplectic_similitude_restriction (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K n combined_coordinate_index) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (is_term_of_coordinate_selection K n' hc hi) (adjoint_relation_of_comparison K Θ)) fun _ => funext_iff

omit hx hw in
include is_term_binary_apply in
theorem ex (s : RationalBoxApproximation Γ S) {U : Γ.α → Type} [∀ a, period_endomorphism_algebra (U a)] [∀ a, Fintype (U a)] (h_mem_1071 : SelfAdjointLieProjection Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => A a × U a) fun z => h z.1 z.2) : DefinableFormula Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine definable_exists_coordinates K t fun Δ σ n x hx => ?_
  refine analytic_polynomial_hypothesis_1.hermitian_pairing_eq_twice_norm_sq K (self_adjoint_lie_projection_reindex K n h_mem_1071) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := exists_computable_bound K n n'
  refine PolynomialMatrices_5.summand_witt_lift K (self_adjoint_lie_projection_reindex K k t) (self_adjoint_lie_projection_reindex K k span_pow_le_derivation_filtration) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := exists_computable_bound K k n''
  have level_coordinate_comparison : complex_coordinate_condition Λ fun z => x (τ (ρ z)) := (coordinate_condition_comp K (exists_computable_bound K n' n'') hx :)
  have p := PolynomialMatrices_5.exists_integral_regular_representation K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K (exists_computable_bound K k' o) (G := h) hh (bounded_bilinear_relation_complexity K hi (map_polynomial_coefficients_2 K (exists_computable_bound K n'' o) hu :) :) :)
  exact ana_103 K (pow_mul_mem_of_span_mul_le K (self_adjoint_lie_projection_reindex K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) level_coordinate_comparison) (ana_103 K
    (exists_product_coeff_of_bounded_degree K (self_adjoint_lie_projection_reindex K k' t) (self_adjoint_lie_projection_reindex K k' span_pow_le_derivation_filtration) (self_adjoint_lie_projection_reindex K k' combined_coordinate_index) (g := fun z => g (σ (τ (ρ z)))) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K k' (G := g) hg) level_coordinate_comparison hw)
    (exi_111 K (self_adjoint_lie_projection_reindex K k' t) (self_adjoint_lie_projection_reindex K k' span_pow_le_derivation_filtration) (self_adjoint_lie_projection_reindex K k' is_term_binary_apply) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p level_coordinate_comparison hw))
end ProjectiveVarieties_1.C.constraint_indicator_product
