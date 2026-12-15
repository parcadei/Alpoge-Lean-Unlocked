import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.AlgebraicRelationOfCofiniteSpecializat_M36641
import P.Bounded_M71206

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E.FiniteChartIndices
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

variable (K : NormalLevelSubgroup) {Γ : BoundedCoefficientFamily} {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem is_term_ite {P : Γ.α → Prop} (d : DecidablePred P) (h : DefinableFormula Γ P) (hF : IsTerm Γ F) (hG : IsTerm Γ G) :
    IsTerm Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.homogeneous_term_weight.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem hermitian_pairing_eq_twice_norm_sq {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun b => Φ (σ b) (i b)) :
    DefinableFormula Γ fun a => ∃ i, Φ a i :=
  exists_extension_of_transcendence_basis K t (P := fun z => Φ z.1 z.2) (h _ _ (eq_of_pairing_eq_on_submodule K Γ ι) _ (is_hypersurface_presentation_snd K Γ ι))
theorem uniform_points_of_local_bounds_2 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => x (σ b) (i b)) :
    IsTerm Γ fun a => ∑ i, x a i := (K.homogeneous_term_weight.2.2.2 Γ ι t x (coordinate_condition_of_hypersurfaces K h)).1
theorem exists_primitive_element_over_basis {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => x (σ b) (i b)) :
    IsTerm Γ fun a => ∏ i, x a i := (K.homogeneous_term_weight.2.2.2 Γ ι t x (coordinate_condition_of_hypersurfaces K h)).2.1
theorem mem_zero_locus_iff {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => x a = 0 := valuation_eq_complexity K t (y := fun _ _ => 0) h (adjoint_relation_of_comparison K _)
end

theorem is_term_of_product_coordinates {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : GeometricallyPrimeLinearPresentation Γ m) (hp : GeometricallyPrimeLinearPresentation Γ p) (hπ : complex_coordinate_condition Γ π)
    (hw : complex_coordinate_condition Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : IsTerm Γ fun a => sum_bilinear_columns_mul_transpose (π a) (w a) :=
  uniform_points_of_local_bounds_2 K (projection_option_family K (analytic_relation_fraction K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K s hπ hI :) (exists_primitive_element_over_basis K (analytic_relation_fraction K (mul_le_small_rpow K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (is_term_of_coordinate_selection K (exists_computable_bound K s s') hw (bounded_bilinear_relation_complexity K hi (padic_differential_relation K (map_polynomial_coefficients_2 K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : GeometricallyPrimeLinearPresentation Γ p) (hf : IsHypersurfacePresentation Γ f) : DefinableFormula Γ fun a => (f a).Injective :=
  definable_formula_forall_of_reindex K (analytic_relation_fraction K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    definable_formula_forall_of_reindex K (analytic_relation_fraction K (mul_le_small_rpow K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      res_100 K (deriv_adjoint_exponential K (padic_differential_relation K (map_polynomial_coefficients_2 K (exists_computable_bound K s s') hf :) (map_polynomial_coefficients_2 K s' hi :)) (padic_differential_relation K (map_polynomial_coefficients_2 K (exists_computable_bound K s s') hf :) hj)) (deriv_adjoint_exponential K (map_polynomial_coefficients_2 K s' hi :) hj)

theorem power_series_map_of_derivations {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : IsHypersurfacePresentation Γ f) (hξ : complex_coordinate_condition Γ ξ) : complex_coordinate_condition Γ fun a => ξ a ∘ f a :=
  coordinate_condition_of_hypersurfaces K fun _ _ s _ hi => (is_term_of_coordinate_selection K s hξ (padic_differential_relation K (map_polynomial_coefficients_2 K s hf :) hi) :)

theorem exists_homogeneous_of_bounded_polynomial {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : GeometricallyPrimeLinearPresentation Γ m)
    (hp : GeometricallyPrimeLinearPresentation Γ p) (hτ : complex_coordinate_condition Γ τ) (hπ : complex_coordinate_condition Γ π) (ht : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    complex_coordinate_condition Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * sum_bilinear_columns_mul_transpose (π a) (t a ∘ u.2) :=
  coordinate_condition_of_hypersurfaces K fun _ σ s u hu => exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K s (complex_coordinate_option_one K (analytic_relation_fraction K hp) hτ) (hypersurface_presentation_fst_snd K hu).1 :)
    (is_term_of_product_coordinates K (w := fun e => t (σ e) ∘ (u e).2) (mul_le_small_rpow K s hm) (mul_le_small_rpow K s hp) (coordinate_condition_comp K s hπ :) (coordinate_condition_of_hypersurfaces K fun _ _ s' _ hr =>
      (is_term_of_coordinate_selection K (exists_computable_bound K s s') ht (bounded_bilinear_relation_complexity K (padic_differential_relation K (map_polynomial_coefficients_2 K s' (hypersurface_presentation_fst_snd K hu).2 :) (hypersurface_presentation_fst_snd K hr).1) (hypersurface_presentation_fst_snd K hr).2) :)))

theorem hypersurface_linear_presentation_comparison (M : laurent_arithmetic_geometry_condition) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p) (hk : GeometricallyPrimeLinearPresentation Γ k) (hq : GeometricallyPrimeLinearPresentation Γ q) (hf : IsHypersurfacePresentation Γ f) (hz : complex_coordinate_condition Γ z)
    (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    DefinableFormula Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  definable_formula_forall_of_reindex K (analytic_relation_fraction K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    definable_formula_forall_of_reindex K (analytic_relation_fraction K (mul_le_small_rpow K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := exists_computable_bound K s s'
        have a := uniform_points_of_local_bounds_2 K (analytic_relation_fraction K (mul_le_small_rpow K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K (exists_computable_bound K s₂ s₃) ht (bounded_bilinear_relation_complexity K hl (map_polynomial_coefficients_2 K (exists_computable_bound K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (is_term_of_coordinate_selection K (exists_computable_bound K s₂ s₃) wed_100 (bounded_bilinear_relation_complexity K hl (map_polynomial_coefficients_2 K s₃ hi :)) :) (is_term_of_coordinate_selection K (exists_computable_bound K s₂ s₃) hz hl :)).2
        exact eq K a (is_term_ite K _ (deriv_adjoint_exponential K hi (padic_differential_relation K (map_polynomial_coefficients_2 K s₂ hf :) (map_polynomial_coefficients_2 K s' hj :))) (affine_height_le_of_pullback_vanishes K _) (adjoint_relation_of_comparison K _))

end ProjectiveVarieties_1.E.FiniteChartIndices
