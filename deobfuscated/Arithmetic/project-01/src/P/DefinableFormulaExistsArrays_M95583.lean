import P.SharpConductorHypotheses_M17918
import P.ExistsUniversalSupportPolynomial_M62707

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 ProjectiveVarieties_1.E ProjectiveVarieties_1.E.FiniteChartIndices
namespace joint_observable_filtration

def has_normalized_inverse_data {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveForm_1.IndependentTriple E τ ∧ π ≠ 0 ∧ (∀ I, bounded_family_relation k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ bounded_family_relation k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ bounded_family_relation k y (z l) ∧ EffectiveForm_1.LocalPeriodChart k τ (z l) (v l)) ∧ (∀ h, (∀ u, bounded_family_relation k y (Ξ h u)) ∧ ∀ a b, bounded_family_relation k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ field_coordinate_relations k y τ π z Ξ t

variable (K : NormalLevelSubgroup) (M : laurent_arithmetic_geometry_condition) (V : parametric_polynomial_definability) (R : local_period_chart_definability) (C : auxiliary_polynomial_bounds_definable) {Γ : BoundedCoefficientFamily} {ι : Γ.α → Type}
  [∀ a, period_endomorphism_algebra (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem ist_100 {f g : Γ.α → ℂ} (hf : IsTerm Γ f) (hg : IsTerm Γ g) : IsTerm Γ fun a => tuple_eval ![f a] (g a) :=
  is_term_congr (is_term_ite K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (adjoint_relation_of_comparison K Γ)) (affine_height_le_of_pullback_vanishes K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [tuple_eval, e]

include M
theorem bounded_doubled_coordinates {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p) (hq : GeometricallyPrimeLinearPresentation Γ q) (hz : complex_coordinate_condition Γ z) (h_loc_23822 : complex_coordinate_condition Γ Ξ) :
    (complex_coordinate_condition Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => tuple_eval ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      complex_coordinate_condition Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, complex_coordinate_condition Γ x → complex_coordinate_condition Γ fun a (u : Fin (p a) × Fin (q a)) => tuple_eval ![Ξ a u] (x a u.2) := fun hx => coordinate_condition_of_hypersurfaces K fun _ _ w _ hu =>
    ist_100 K (is_term_of_coordinate_selection K w h_loc_23822 hu :) (is_term_of_coordinate_selection K w hx (hypersurface_presentation_fst_snd K hu).2 :)
  have s2 : complex_coordinate_condition Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have mul_vec_eq_zero_of_det_ne_zero : complex_coordinate_condition Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ h_loc_23822 h_loc_23822).1
  exact ⟨is_term_congr (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (pri_110 K (analytic_relation_fraction K hp) (analytic_relation_fraction K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    is_term_congr (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (pri_110 K (analytic_relation_fraction K hp) (analytic_relation_fraction K hq)) mul_vec_eq_zero_of_det_ne_zero mul_vec_eq_zero_of_det_ne_zero) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : IrreducibleChartCriterion Γ E b b q c m y τ) (hz : complex_coordinate_condition Γ z)
    (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (h_loc_23822 : complex_coordinate_condition Γ Ξ) (ht : complex_coordinate_condition Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    DefinableFormula Γ fun a => (∀ u, bounded_family_relation (b a) (y a) (Ξ a u)) ∧ ∀ i k, bounded_family_relation (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  ana_103 K (definable_formula_forall_of_reindex K (pri_110 K (analytic_relation_fraction K h.p) (analytic_relation_fraction K h.q)) (Φ := fun a u => bounded_family_relation (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w h_loc_23822 hi :) :))
    (definable_formula_forall_of_reindex K (analytic_relation_fraction K h.p) (Φ := fun a i => ∀ k, bounded_family_relation (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      definable_formula_forall_of_reindex K (analytic_relation_fraction K (mul_le_small_rpow K s h.p)) (Φ := fun e k => bounded_family_relation (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := exists_computable_bound K s s'
        have a := uniform_points_of_local_bounds_2 K (analytic_relation_fraction K (mul_le_small_rpow K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K (exists_computable_bound K s₂ s₃) ht (bounded_bilinear_relation_complexity K hj (map_polynomial_coefficients_2 K (exists_computable_bound K s' s₃) hi :)) :)
            (uniform_points_of_local_bounds_2 K (analytic_relation_fraction K (mul_le_small_rpow K (exists_computable_bound K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K (exists_computable_bound K (exists_computable_bound K s₂ s₃) s₄) h_loc_23822 (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (is_term_of_coordinate_selection K (exists_computable_bound K (exists_computable_bound K s₂ s₃) s₄) wed_100 (bounded_bilinear_relation_complexity K hl (map_polynomial_coefficients_2 K (exists_computable_bound K s₃ s₄) hk :)) :) (is_term_of_coordinate_selection K (exists_computable_bound K (exists_computable_bound K s₂ s₃) s₄) hz hl :)).2)
        exact ana_103 K (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K s₂) (is_term_of_coordinate_selection K s₂ ht (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K s' hi :) hk) :) :) (eq K a (is_term_ite K _ (deriv_adjoint_exponential K hk (map_polynomial_coefficients_2 K s' hi :)) (affine_height_le_of_pullback_vanishes K _) (adjoint_relation_of_comparison K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem norm_sq_mul_pow_le_sum_of_squares (h : IrreducibleChartCriterion Γ E b b q c m y τ) (hz : complex_coordinate_condition Γ z) (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_loc_23822 : complex_coordinate_condition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : complex_coordinate_condition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : complex_coordinate_condition Γ π) :
    DefinableFormula Γ fun a => has_normalized_inverse_data (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := analytic_relation_fraction K h.p
  have h_loc_16677 := pri_110 K yp (analytic_relation_fraction K h.q)
  have period_form_pairing := projection_option_family K yp h.m
  have pair_condition_1 := pri_110 K (self_adjoint_lie_projection_option K yp) period_form_pairing
  have derivation_expansion_with_integral_remainder := self_adjoint_lie_projection_sum K pair_condition_1 h_loc_16677
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have det_102 := definable_formula_forall_of_reindex K period_form_pairing (Φ := fun a I => bounded_family_relation (b a) (y a) (π a I)) fun _ _ w _ hi => (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w hπ hi :) :)
  have dominates_ackermann_of_graded_generators := definable_formula_forall_of_reindex K yp (Φ := fun a i => τ a i ≠ 0 ∧ bounded_family_relation (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    ana_103 K (degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w h.τ hi :) :) (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w h.τ hi :) :)
  have inv_seven_mem_valuation_subring := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.q) (Φ := fun a l => z a l ≠ 0 ∧ bounded_family_relation (b a) (y a) (z a l) ∧ EffectiveForm_1.LocalPeriodChart (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := is_term_of_coordinate_selection K w hz hl
    have deformed_anticommutator : complex_coordinate_condition Δ fun e => v (σ e) (l e) := (valuation_prod_mul_det_le K (coordinate_condition_comp K w wed_100 :) hl :)
    exact ana_103 K (degree_sum_le_cubic_bound K x) (ana_103 K (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) x) ((R Δ (fun e => Fin (p (σ e))) (analytic_relation_fraction K (mul_le_small_rpow K w h.p)) _ _ (mul_le_small_rpow K w h.b) (coordinate_condition_comp K w h.τ :)).2 _ _ x deformed_anticommutator))
  have r : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), IsHypersurfacePresentation Δ j → complex_coordinate_condition Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (valuation_prod_mul_det_le K (coordinate_condition_comp K w h_loc_23822 :) hj :)
  have h_loc_5823 := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.c) (Φ := fun a j => (∀ u, bounded_family_relation (b a) (y a) (Ξ a j u)) ∧ ∀ i k, bounded_family_relation (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.exists_simple_lie_algebra_realization K w) (coordinate_condition_comp K w hz :) (coordinate_condition_comp K w wed_100 :) (r Δ σ w j hj) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) hj :)
  have a : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), IsHypersurfacePresentation Δ j →
      complex_coordinate_condition Δ fun e => one_le_valuation_of_integral_ratios (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : complex_coordinate_condition Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => ordered_iso_mul_inv (u.1.elim 1 (τ (σ e)) * sum_bilinear_columns_mul_transpose (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      ist_101 K M (exists_homogeneous_of_bounded_polynomial K (t := fun e => t (σ e) (j e)) (mul_le_small_rpow K w h.m) (mul_le_small_rpow K w h.p) (coordinate_condition_comp K w h.τ :) (coordinate_condition_comp K w hπ :) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) hj :))
    have a2 : complex_coordinate_condition Δ fun e u => ordered_iso_mul_inv (Ξ (σ e) (j e) u) := ist_101 K M (r Δ σ w j hj)
    have s := PolynomialSubstitution_20.has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K w pair_condition_1 :) a1 a2
    exact s
  have h_loc_2295 := C Γ (fun _ => Unit) (self_adjoint_projection_unit K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => one_le_valuation_of_integral_ratios (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) derivation_expansion_with_integral_remainder h.b h.c (adjoint_relation_of_comparison K _)
    (coordinate_condition_of_hypersurfaces K fun Δ σ w _ hr => (is_term_eval_section K (a Δ σ w _ (hypersurface_presentation_fst_snd K hr).1) (hypersurface_presentation_fst_snd K hr).2 :)) (adjoint_relation_of_comparison K _)
  have h_loc_9688 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (one_le_valuation_of_integral_ratios (τ a) (π a) (Ξ a j) (t a j)) fun u => tuple_eval ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (self_adjoint_lie_projection_sum K derivation_expansion_with_integral_remainder (self_adjoint_lie_projection_sum K h_loc_16677 h_loc_16677)) h.b h.c h.y
    (coordinate_condition_of_hypersurfaces K fun Δ σ w _ hr => by
      have j := (hypersurface_presentation_fst_snd K hr).1
      have s := is_term_eval_section K (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K w derivation_expansion_with_integral_remainder :) (a Δ σ w _ j) (bounded_doubled_coordinates K M (mul_le_small_rpow K w h.p) (mul_le_small_rpow K w h.q) (coordinate_condition_comp K w hz :) (r Δ σ w _ j)).1) (hypersurface_presentation_fst_snd K hr).2
      exact s)
    (coordinate_condition_of_hypersurfaces K fun Δ σ w _ hr => by
      have z0 : complex_coordinate_condition Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := adjoint_relation_of_comparison K _
      have s := is_term_eval_section K (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K w derivation_expansion_with_integral_remainder :) z0 (bounded_doubled_coordinates K M (mul_le_small_rpow K w h.p) (mul_le_small_rpow K w h.q) (coordinate_condition_comp K w hz :) (r Δ σ w _ (hypersurface_presentation_fst_snd K hr).1)).2) (hypersurface_presentation_fst_snd K hr).2
      exact s)
  have s := ana_103 K s1 (ana_103 K (not_adjoint_spectral_of_saturation K (mem_zero_locus_iff K period_form_pairing hπ)) (ana_103 K det_102 (ana_103 K dominates_ackermann_of_graded_generators (ana_103 K inv_seven_mem_valuation_subring (ana_103 K h_loc_5823 (ana_103 K h_loc_2295 h_loc_9688))))))
  exact s

theorem definable_formula_exists_arrays (h : IrreducibleChartCriterion Γ E b b q c m y τ) (hz : complex_coordinate_condition Γ z) (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (h_loc_23822 : complex_coordinate_condition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    DefinableFormula Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), has_normalized_inverse_data (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := definable_exists_coordinates K (pri_110 K (analytic_relation_fraction K h.c) (pri_110 K (analytic_relation_fraction K h.p) (analytic_relation_fraction K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      has_normalized_inverse_data (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    definable_exists_coordinates K (self_adjoint_lie_projection_reindex K w (projection_option_family K (analytic_relation_fraction K h.p) h.m) :) (Φ := fun e π => has_normalized_inverse_data (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        norm_sq_mul_pow_le_sum_of_squares K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w'))
          (coordinate_condition_comp K (exists_computable_bound K w w') hz :) (coordinate_condition_comp K (exists_computable_bound K w w') wed_100 :) (coordinate_condition_comp K (exists_computable_bound K w w') h_loc_23822 :) (coordinate_condition_comp K w' hT :) hπ
  exact symplectic_similitude_restriction s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem definable_exists_finite_coefficient_data (h : IrreducibleChartCriterion Γ E b b q c m y τ) (hz : complex_coordinate_condition Γ z) :
    DefinableFormula Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), has_normalized_inverse_data (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := definable_exists_coordinates K (pri_110 K (analytic_relation_fraction K h.q) (analytic_relation_fraction K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), has_normalized_inverse_data (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    definable_exists_coordinates K (self_adjoint_lie_projection_reindex K w (pri_110 K (analytic_relation_fraction K h.c) (pri_110 K (analytic_relation_fraction K h.p) (analytic_relation_fraction K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), has_normalized_inverse_data (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => definable_formula_exists_arrays K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (coordinate_condition_comp K (exists_computable_bound K w w') hz :) (coordinate_condition_comp K w' hU :) hW
  exact symplectic_similitude_restriction s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def Con_100 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), has_normalized_inverse_data E e y τ z v Ξ t π

theorem definable_exists_det_product (h : IrreducibleChartCriterion Γ E b b q b b y τ) : DefinableFormula Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, Con_100 (E a) (b a) (y a) (τ a) (q a) c m :=
  definable_bounded_exists K h.b (Φ := fun a c => ∃ m ≤ b a, Con_100 (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    definable_bounded_exists K (mul_le_small_rpow K w h.b) (Φ := fun e m => Con_100 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      definable_exists_coordinates K (analytic_relation_fraction K (mul_le_small_rpow K (exists_computable_bound K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          has_normalized_inverse_data (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.exists_simple_lie_algebra_realization K (exists_computable_bound K (exists_computable_bound K w w') w₃)
        definable_exists_finite_coefficient_data K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, mul_le_small_rpow K (exists_computable_bound K w' w₃) hc, mul_le_small_rpow K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end joint_observable_filtration

theorem finite_bound_of_polynomial_extension : PolynomialExtensionAxioms → definable_arithmetic_tuple_condition := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toNormalLevelSubgroup
  have h : FiniteChartIndices.IrreducibleChartCriterion Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := definable_bounded_exists K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, joint_observable_filtration.Con_100 (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.exists_simple_lie_algebra_realization K w
    joint_observable_filtration.definable_exists_det_product K o.more o.polynomial_composition_condition o.multivariate_polynomial_condition_50 o.finite_index_condition_11 ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties_1.C
