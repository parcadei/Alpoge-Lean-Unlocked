import P.InseparableResidueComparison_M45289
import P.ExistsHomogeneousOfBoundedPolynomial_M79793

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
namespace FiniteChartIndices

def tensor_parameter_relations {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveForm_1.IndependentTriple E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, bounded_family_relation e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ bounded_family_relation e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ bounded_family_relation e y (z l) ∧ EffectiveForm_1.LocalPeriodChart e ξ (z l) (v l) ∧ ∀ h a, bounded_family_relation e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    AuxiliaryPolynomialBounds e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t h ∘ u.2))) (fun _ _ => 0) ∧
    AuxiliaryPolynomialBounds e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => tuple_eval (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure IrreducibleChartCriterion (Γ : BoundedCoefficientFamily) {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : SelfAdjointLieProjection Γ ι
  E : GeometricallyPrimeLinearPresentation Γ E
  b : GeometricallyPrimeLinearPresentation Γ b
  k : GeometricallyPrimeLinearPresentation Γ k
  q : GeometricallyPrimeLinearPresentation Γ q
  c : GeometricallyPrimeLinearPresentation Γ c
  m : GeometricallyPrimeLinearPresentation Γ m
  p : GeometricallyPrimeLinearPresentation Γ p
  y : complex_coordinate_condition Γ y
  τ : complex_coordinate_condition Γ τ

variable (K : NormalLevelSubgroup) (M : laurent_arithmetic_geometry_condition) (V : parametric_polynomial_definability) (R : local_period_chart_definability) (C : auxiliary_polynomial_bounds_definable) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, period_endomorphism_algebra (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem IrreducibleChartCriterion.exists_simple_lie_algebra_realization (h : IrreducibleChartCriterion Γ E b k q c m y τ) (w : DifferentialLieComparison Γ Δ σ) : IrreducibleChartCriterion Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨self_adjoint_lie_projection_reindex K w h.t, mul_le_small_rpow K w h.E, mul_le_small_rpow K w h.b, mul_le_small_rpow K w h.k, mul_le_small_rpow K w h.q, mul_le_small_rpow K w h.c, mul_le_small_rpow K w h.m, mul_le_small_rpow K w h.p, (coordinate_condition_comp K w h.y :), (coordinate_condition_comp K w h.τ :)⟩

theorem def_101 (hp : GeometricallyPrimeLinearPresentation Γ p) (hτ : complex_coordinate_condition Γ τ) (hg : IsTerm Γ g) : IsTerm Γ fun a => tuple_eval (τ a) (g a) :=
  is_term_congr (is_term_ite K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (mem_zero_locus_iff K (analytic_relation_fraction K hp) hτ) (affine_height_le_of_pullback_vanishes K Γ) hg) fun a => by
    unfold tuple_eval
    split_ifs <;> rfl

include M
theorem ist_101 (hg : IsTerm Γ g) : IsTerm Γ fun a => ordered_iso_mul_inv (g a) :=
  is_term_ite K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (adjoint_relation_of_comparison K Γ)) (affine_height_le_of_pullback_vanishes K Γ) (M.2.1 Γ g g hg hg).1

theorem exists_universal_support_polynomial {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p) (hq : GeometricallyPrimeLinearPresentation Γ q) (hz : complex_coordinate_condition Γ z)
    (ht : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : complex_coordinate_condition Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      tuple_eval (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, complex_coordinate_condition Γ x → complex_coordinate_condition Γ fun a l => tuple_eval (t a l) (x a l) := fun hx => coordinate_condition_of_hypersurfaces K fun _ σ w l hl =>
    def_101 K (τ := fun e => t (σ e) (l e)) (mul_le_small_rpow K w hp) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) hl :) (is_term_of_coordinate_selection K w hx hl :)
  have s2 : complex_coordinate_condition Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact is_term_congr (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (analytic_relation_fraction K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem valuation_eval_degree_bound (h : IrreducibleChartCriterion Γ E b k q c m y τ) (hg : IsTerm Γ g) : DefinableFormula Γ fun a => bounded_family_relation (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem definable_chart_fiber_condition {l : ∀ a, Fin (q a)} (h : IrreducibleChartCriterion Γ E b k q c m y τ)
    (ht : complex_coordinate_condition Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : IsHypersurfacePresentation Γ l) :
    DefinableFormula Γ fun a => ∀ j i, bounded_family_relation (b a) (y a) (t a j (l a) i) :=
  definable_formula_forall_of_reindex K (analytic_relation_fraction K h.c) (Φ := fun a j => ∀ i, bounded_family_relation (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    definable_formula_forall_of_reindex K (analytic_relation_fraction K (mul_le_small_rpow K w h.p)) (Φ := fun e i => bounded_family_relation (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (is_term_of_coordinate_selection K (exists_computable_bound K w w') ht (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K w' hj :) (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K (exists_computable_bound K w w') hl :) hi)) :) :)

include V R C
theorem chart_coordinate_criterion (h : IrreducibleChartCriterion Γ E b k q c m y τ) (hf : IsHypersurfacePresentation Γ f) (hξ : complex_coordinate_condition Γ ξ) (hz : complex_coordinate_condition Γ z)
    (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : complex_coordinate_condition Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : complex_coordinate_condition Γ π) :
    DefinableFormula Γ fun a => tensor_parameter_relations (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := analytic_relation_fraction K h.p
  have h_loc_16677 := analytic_relation_fraction K h.q
  have period_form_pairing := projection_option_family K yp h.m
  have pair_condition_1 := pri_110 K (self_adjoint_lie_projection_option K yp) (projection_option_family K h_loc_16677 h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (analytic_relation_fraction K h.k) E ξ h.E hξ).1
  have det_102 := definable_formula_forall_of_reindex K period_form_pairing (Φ := fun a I => bounded_family_relation (b a) (y a) (π a I)) fun _ _ w _ hi => (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w hπ hi :) :)
  have dominates_ackermann_of_graded_generators := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ bounded_family_relation (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    ana_103 K (degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w hξ hi :) :) (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w hξ hi :) :)
  have inv_seven_mem_valuation_subring := definable_formula_forall_of_reindex K h_loc_16677 (Φ := fun a l => z a l ≠ 0 ∧ bounded_family_relation (b a) (y a) (z a l) ∧ EffectiveForm_1.LocalPeriodChart (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, bounded_family_relation (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := is_term_of_coordinate_selection K w hz hl
    have deformed_anticommutator : complex_coordinate_condition Δ fun e => v (σ e) (l e) := (valuation_prod_mul_det_le K (coordinate_condition_comp K w wed_100 :) hl :)
    exact ana_103 K (degree_sum_le_cubic_bound K x) (ana_103 K (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) x) (ana_103 K
      ((R Δ (fun e => Fin (k (σ e))) (analytic_relation_fraction K (mul_le_small_rpow K w h.k)) _ _ (mul_le_small_rpow K w h.b) (coordinate_condition_comp K w hξ :)).2 _ _ x deformed_anticommutator)
      (definable_chart_fiber_condition K V (t := fun e => t (σ e)) (h.exists_simple_lie_algebra_realization K w) (coordinate_condition_comp K w ht :) hl)))
  have h_loc_5823 := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => hypersurface_linear_presentation_comparison K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (mul_le_small_rpow K w h.p) (mul_le_small_rpow K w h.k) (mul_le_small_rpow K w h.q)
      (map_polynomial_coefficients_2 K w hf :) (coordinate_condition_comp K w hz :) (coordinate_condition_comp K w wed_100 :) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) hj :)
  have a : ∀ (Δ : BoundedCoefficientFamily) (σ : Δ.α → Γ.α), DifferentialLieComparison Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), IsHypersurfacePresentation Δ j →
      complex_coordinate_condition Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        ordered_iso_mul_inv (u.1.elim 1 (τ (σ e)) * sum_bilinear_columns_mul_transpose (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    ist_101 K M (exists_homogeneous_of_bounded_polynomial K (t := fun e => t (σ e) (j e)) (mul_le_small_rpow K w h.m) (mul_le_small_rpow K w h.p) (coordinate_condition_comp K w h.τ :) (coordinate_condition_comp K w hπ :) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) hj :))
  have h_loc_2295 := C Γ (fun _ => Unit) (self_adjoint_projection_unit K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => ordered_iso_mul_inv (u.1.elim 1 (τ a) * sum_bilinear_columns_mul_transpose (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) pair_condition_1 h.b h.c (adjoint_relation_of_comparison K _)
    (coordinate_condition_of_hypersurfaces K fun Δ σ w _ hr => (is_term_eval_section K (a Δ σ w _ (hypersurface_presentation_fst_snd K hr).1) (hypersurface_presentation_fst_snd K hr).2 :)) (adjoint_relation_of_comparison K _)
  have h_loc_9688 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => ordered_iso_mul_inv (u.1.elim 1 (τ a) * sum_bilinear_columns_mul_transpose (π a) (t a j ∘ u.2)))
      fun l => tuple_eval (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (self_adjoint_lie_projection_sum K pair_condition_1 (self_adjoint_lie_projection_sum K h_loc_16677 h_loc_16677)) h.b h.c h.y
    (coordinate_condition_of_hypersurfaces K fun Δ σ w r hr => by
      have j := (hypersurface_presentation_fst_snd K hr).1
      have s := is_term_eval_section K (PolynomialSubstitution_20.has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K w pair_condition_1 :) (a Δ σ w _ j) (exists_universal_support_polynomial K M (t := fun e => t (σ e) (r e).1) (mul_le_small_rpow K w h.p) (mul_le_small_rpow K w h.q)
        (coordinate_condition_comp K w hz :) (valuation_prod_mul_det_le K (coordinate_condition_comp K w ht :) j :))) (hypersurface_presentation_fst_snd K hr).2
      exact s) (adjoint_relation_of_comparison K _)
  have s := ana_103 K s1 (ana_103 K (inj K h.p hf) (ana_103 K (valuation_eq_complexity K yp h.τ (power_series_map_of_derivations K hf hξ)) (ana_103 K (not_adjoint_spectral_of_saturation K (mem_zero_locus_iff K period_form_pairing hπ))
    (ana_103 K det_102 (ana_103 K dominates_ackermann_of_graded_generators (ana_103 K inv_seven_mem_valuation_subring (ana_103 K h_loc_5823 (ana_103 K h_loc_2295 h_loc_9688))))))))
  exact s

theorem definable_formula_exists_arrays (h : IrreducibleChartCriterion Γ E b k q c m y τ) (hf : IsHypersurfacePresentation Γ f) (hξ : complex_coordinate_condition Γ ξ) (hz : complex_coordinate_condition Γ z)
    (wed_100 : complex_coordinate_condition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    DefinableFormula Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      tensor_parameter_relations (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := definable_exists_coordinates K (pri_110 K (analytic_relation_fraction K h.c) (pri_110 K (analytic_relation_fraction K h.q) (analytic_relation_fraction K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      tensor_parameter_relations (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    definable_exists_coordinates K (self_adjoint_lie_projection_reindex K w (projection_option_family K (analytic_relation_fraction K h.p) h.m) :) (Φ := fun e π => tensor_parameter_relations (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        chart_coordinate_criterion K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w'))
          (map_polynomial_coefficients_2 K (exists_computable_bound K w w') hf :) (coordinate_condition_comp K (exists_computable_bound K w w') hξ :) (coordinate_condition_comp K (exists_computable_bound K w w') hz :) (coordinate_condition_comp K (exists_computable_bound K w w') wed_100 :) (coordinate_condition_comp K w' hT :) hπ
  exact symplectic_similitude_restriction s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem definable_exists_finite_coefficient_data (h : IrreducibleChartCriterion Γ E b k q c m y τ) (hf : IsHypersurfacePresentation Γ f) (hξ : complex_coordinate_condition Γ ξ) :
    DefinableFormula Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), tensor_parameter_relations (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := definable_exists_coordinates K (analytic_relation_fraction K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), tensor_parameter_relations (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    definable_exists_coordinates K (self_adjoint_lie_projection_reindex K w (pri_110 K (analytic_relation_fraction K h.q) (analytic_relation_fraction K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), tensor_parameter_relations (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => definable_formula_exists_arrays K M V R C (v := fun e l i => U e (l, i)) (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (map_polynomial_coefficients_2 K (exists_computable_bound K w w') hf :)
        (coordinate_condition_comp K (exists_computable_bound K w w') hξ :) (coordinate_condition_comp K w' hz :) hU
  exact symplectic_similitude_restriction s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def determinant_product_equations {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    tensor_parameter_relations E e y τ f ξ z v t π

theorem definable_determinant_product_equations (h : IrreducibleChartCriterion Γ E b k q c m y τ) : DefinableFormula Γ fun a => determinant_product_equations (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  hermitian_pairing_eq_twice_norm_sq K (projection_option_family K (analytic_relation_fraction K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), tensor_parameter_relations (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => definable_exists_coordinates K (analytic_relation_fraction K (mul_le_small_rpow K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        tensor_parameter_relations (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => definable_exists_finite_coefficient_data K M V R C (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (map_polynomial_coefficients_2 K w' hf :) hξ

theorem definable_exists_det_product (h : IrreducibleChartCriterion Γ E b k q b b y τ) : DefinableFormula Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, determinant_product_equations (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  definable_bounded_exists K h.b (Φ := fun a c => ∃ m ≤ b a, determinant_product_equations (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    definable_bounded_exists K (mul_le_small_rpow K w h.b) (Φ := fun e m => determinant_product_equations (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')
      definable_determinant_product_equations K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, mul_le_small_rpow K w' hc, hm, h'.p, h'.y, h'.τ⟩
end FiniteChartIndices

theorem finite_condition_of_effective_level : EffectiveLevelHypotheses → definable_valuation_tuple_condition := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toNormalLevelSubgroup
  have h : FiniteChartIndices.IrreducibleChartCriterion Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := definable_bounded_exists K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, FiniteChartIndices.determinant_product_equations (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    definable_bounded_exists K (mul_le_small_rpow K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), FiniteChartIndices.determinant_product_equations (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')
      FiniteChartIndices.definable_exists_det_product K o.more o.polynomial_composition_condition o.multivariate_polynomial_condition_50 o.finite_index_condition_11 ⟨h'.t, h'.E, h'.b, mul_le_small_rpow K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties_1.E
