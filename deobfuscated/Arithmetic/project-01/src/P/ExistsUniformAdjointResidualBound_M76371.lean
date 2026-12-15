import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions PolynomialSubstitution_20
namespace CoordinateDifferentiation

def tensor_parameter_relations {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  IndependentTriple E τ ∧ f ≠ 0 ∧ bounded_family_relation b y f ∧ (∀ a, τ a ≠ 0 ∧ bounded_family_relation b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ exists_section_derivative_matrix (u j) (v j) ≠ 0 ∧ bounded_family_relation b y (ξ j) ∧ ∀ i, bounded_family_relation b y (u j i) ∧ LocalPeriodChart b τ (u j i) fun a => v j a i) ∧
  AuxiliaryPolynomialBounds b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => exists_section_derivative_matrix (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  AuxiliaryPolynomialBounds b y (fun j => exi_138 ((exists_section_derivative_matrix (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure IrreducibleChartCriterion (Γ : BoundedCoefficientFamily) {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : SelfAdjointLieProjection Γ ι
  E : GeometricallyPrimeLinearPresentation Γ E
  b : GeometricallyPrimeLinearPresentation Γ b
  m : GeometricallyPrimeLinearPresentation Γ m
  c : GeometricallyPrimeLinearPresentation Γ c
  p : GeometricallyPrimeLinearPresentation Γ p
  y : complex_coordinate_condition Γ y
  τ : complex_coordinate_condition Γ τ

variable (K : NormalLevelSubgroup) (M : laurent_arithmetic_geometry_condition) (V : parametric_polynomial_definability) (R : local_period_chart_definability) (C : auxiliary_polynomial_bounds_definable) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, period_endomorphism_algebra (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem exists_monic_division_degree_bound (hf : IsTerm Γ f) (hg : IsTerm Γ g) : IsTerm Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem exists_uniform_adjoint_residual_bound (hf : IsTerm Γ f) : IsTerm Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem IrreducibleChartCriterion.exists_simple_lie_algebra_realization (h : IrreducibleChartCriterion Γ E b m c y τ) (w : DifferentialLieComparison Γ Δ σ) : IrreducibleChartCriterion Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨self_adjoint_lie_projection_reindex K w h.t, mul_le_small_rpow K w h.E, mul_le_small_rpow K w h.b, mul_le_small_rpow K w h.m, mul_le_small_rpow K w h.c, mul_le_small_rpow K w h.p, (coordinate_condition_comp K w h.y :), (coordinate_condition_comp K w h.τ :)⟩

include M
theorem is_term_section_matrix {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p) (hu : complex_coordinate_condition Γ u)
    (wed_100 : complex_coordinate_condition Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : IsTerm Γ fun a => exists_section_derivative_matrix (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (coordinate_condition_of_hypersurfaces K fun _ _ w _ hq => (exists_monic_division_degree_bound M (is_term_of_coordinate_selection K w wed_100 hq :) (is_term_of_coordinate_selection K w hu (hypersurface_presentation_fst_snd K hq).2 :) :))

theorem definable_vector_combination {u : ∀ a, Fin (p a) → ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p) (hf : IsTerm Γ f) (hτ : complex_coordinate_condition Γ τ) (hu : complex_coordinate_condition Γ u) (hg : IsTerm Γ g) :
    complex_coordinate_condition Γ fun a => exi_138 (f a) (τ a) (u a) (g a) := by
  have y := analytic_relation_fraction K hp
  have s1 : complex_coordinate_condition Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    exists_monic_division_degree_bound M (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun a => Option (Fin (p a))) hf) (complex_coordinate_option_one K y hτ)
  have s2 : complex_coordinate_condition Γ fun a i => (u a i)⁻¹ := exists_uniform_adjoint_residual_bound M hu
  have s := has_deriv_at_matrix_subst K (self_adjoint_lie_projection_option K y) s1 (coordinate_condition_option K (self_adjoint_lie_projection_sum K y y) (has_deriv_at_matrix_subst K y hu s2) (exists_uniform_adjoint_residual_bound M hg))
  exact s

theorem exists_common_pullback_ring (hp : GeometricallyPrimeLinearPresentation Γ p) (hg : IsTerm Γ g) : complex_coordinate_condition Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  has_deriv_at_matrix_subst K (self_adjoint_lie_projection_option K (analytic_relation_fraction K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (adjoint_relation_of_comparison K _)
    (matrix_tuple_value K (eq_of_pairing_eq_on_submodule K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (exists_uniform_adjoint_residual_bound M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem valuation_eval_degree_bound (h : IrreducibleChartCriterion Γ E b m c y τ) (hf : IsTerm Γ f) : DefinableFormula Γ fun a => bounded_family_relation (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem definable_coordinate_bounds {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : IrreducibleChartCriterion Γ E b m c y τ) (hu : complex_coordinate_condition Γ u)
    (wed_100 : complex_coordinate_condition Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    DefinableFormula Γ fun a => ∀ i, bounded_family_relation (b a) (y a) (u a i) ∧ LocalPeriodChart (b a) (τ a) (u a i) fun l => v a l i :=
  definable_formula_forall_of_reindex K (analytic_relation_fraction K h.p) (Φ := fun a i => bounded_family_relation (b a) (y a) (u a i) ∧ LocalPeriodChart (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.exists_simple_lie_algebra_realization K w
    have x := is_term_of_coordinate_selection K w hu hi
    have z : complex_coordinate_condition Δ fun e l => v (σ e) l (i e) := coordinate_condition_of_hypersurfaces K fun _ _ w' _ hl => (is_term_of_coordinate_selection K (exists_computable_bound K w w') wed_100 (bounded_bilinear_relation_complexity K hl (map_polynomial_coefficients_2 K w' hi :) :) :)
    exact ana_103 K (valuation_eval_degree_bound V h' x) ((R Δ (fun e => Fin (p (σ e))) (analytic_relation_fraction K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem chart_coordinate_criterion (h : IrreducibleChartCriterion Γ E b m c y τ) (hu : complex_coordinate_condition Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (wed_100 : complex_coordinate_condition Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : complex_coordinate_condition Γ ξ) (hf : IsTerm Γ f) :
    DefinableFormula Γ fun a => tensor_parameter_relations (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := analytic_relation_fraction K h.p
  have blo_104 : complex_coordinate_condition Γ fun a j => exists_section_derivative_matrix (u a j) (v a j) := coordinate_condition_of_hypersurfaces K fun _ σ w j hj =>
    is_term_section_matrix K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (mul_le_small_rpow K w h.p) (valuation_prod_mul_det_le K (coordinate_condition_comp K w hu :) hj :)
      (valuation_prod_mul_det_le K (coordinate_condition_comp K w wed_100 :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := definable_formula_forall_of_reindex K yp (Φ := fun a i => τ a i ≠ 0 ∧ bounded_family_relation (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    ana_103 K (degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w h.τ hi :) :) (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w h.τ hi :) :)
  have mul_vec_eq_zero_of_det_ne_zero := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ exists_section_derivative_matrix (u a j) (v a j) ≠ 0 ∧ bounded_family_relation (b a) (y a) (ξ a j) ∧
      ∀ i, bounded_family_relation (b a) (y a) (u a j i) ∧ LocalPeriodChart (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    ana_103 K (degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w hξ hj :) :) (ana_103 K (degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w blo_104 hj :) :) (ana_103 K (valuation_eval_degree_bound V (h.exists_simple_lie_algebra_realization K w) (is_term_of_coordinate_selection K w hξ hj :) :)
      (definable_coordinate_bounds K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.exists_simple_lie_algebra_realization K w) (valuation_prod_mul_det_le K (coordinate_condition_comp K w hu :) hj :)
        (valuation_prod_mul_det_le K (coordinate_condition_comp K w wed_100 :) hj :))))
  have determinant_product_equations_of_pos := C Γ (fun _ => Unit) (self_adjoint_projection_unit K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => exists_section_derivative_matrix (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (self_adjoint_lie_projection_option K yp) h.b h.c (adjoint_relation_of_comparison K _)
    (coordinate_condition_of_hypersurfaces K fun _ _ w _ hq => (exists_monic_division_degree_bound M (exists_monic_division_degree_bound M (exists_uniform_valuation_bound_of_is_algebraic K (is_term_of_coordinate_selection K w blo_104 (hypersurface_presentation_fst_snd K hq).1 :) (mul_le_small_rpow K w h.m)) (matrix_tuple_value K w hf))
      (is_term_of_coordinate_selection K w (complex_coordinate_option_one K yp h.τ) (hypersurface_presentation_fst_snd K hq).2 :) :)) (adjoint_relation_of_comparison K _)
  have det_102 := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => exi_138 ((exists_section_derivative_matrix (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (self_adjoint_lie_projection_sum K (self_adjoint_lie_projection_option K yp) (self_adjoint_lie_projection_option K (self_adjoint_lie_projection_sum K yp yp))) h.b h.c h.y
    (coordinate_condition_of_hypersurfaces K fun _ _ w _ hq => by
      have j := (hypersurface_presentation_fst_snd K hq).1
      have x := is_term_of_coordinate_selection K w hξ j
      have s := is_term_eval_section K (definable_vector_combination K M (mul_le_small_rpow K w h.p) (exists_monic_division_degree_bound M (exists_uniform_valuation_bound_of_is_algebraic K (exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K w blo_104 j :) x) (mul_le_small_rpow K w h.m)) (matrix_tuple_value K w hf)) (coordinate_condition_comp K w h.τ :)
        (valuation_prod_mul_det_le K (coordinate_condition_comp K w hu :) j :) x) (hypersurface_presentation_fst_snd K hq).2
      exact s)
    (coordinate_condition_of_hypersurfaces K fun _ _ w _ hq => (is_term_eval_section K (exists_common_pullback_ring K M (mul_le_small_rpow K w h.p) (is_term_of_coordinate_selection K w hξ (hypersurface_presentation_fst_snd K hq).1 :)) (hypersurface_presentation_fst_snd K hq).2 :))
  have s := ana_103 K s1 (ana_103 K (degree_sum_le_cubic_bound K hf) (ana_103 K (valuation_eval_degree_bound V h hf) (ana_103 K s2 (ana_103 K mul_vec_eq_zero_of_det_ne_zero (ana_103 K determinant_product_equations_of_pos det_102)))))
  exact s

theorem definable_formula_exists_arrays (h : IrreducibleChartCriterion Γ E b m c y τ) (hu : complex_coordinate_condition Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (wed_100 : complex_coordinate_condition Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    DefinableFormula Γ fun a => ∃ ξ f, tensor_parameter_relations (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  definable_exists_coordinates K (analytic_relation_fraction K h.c) (Φ := fun a ξ => ∃ f, tensor_parameter_relations (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    definable_exists_of_reindexing K (Φ := fun e f => tensor_parameter_relations (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => chart_coordinate_criterion K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (coordinate_condition_comp K (exists_computable_bound K w w') hu :) (coordinate_condition_comp K (exists_computable_bound K w w') wed_100 :) (coordinate_condition_comp K w' hξ :) hf

theorem definable_exists_finite_coefficient_data (h : IrreducibleChartCriterion Γ E b m c y τ) : DefinableFormula Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    tensor_parameter_relations (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := analytic_relation_fraction K h.p
  have derivation_expansion_with_integral_remainder := analytic_relation_fraction K h.c
  have s := definable_exists_coordinates K (pri_110 K derivation_expansion_with_integral_remainder yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      tensor_parameter_relations (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    definable_exists_coordinates K (self_adjoint_lie_projection_reindex K w (pri_110 K derivation_expansion_with_integral_remainder (pri_110 K yp yp)) :) (Φ := fun e W => ∃ ξ f, tensor_parameter_relations (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        definable_formula_exists_arrays K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w'))
          (coordinate_condition_comp K w' hU :) hW
  exact symplectic_similitude_restriction s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end CoordinateDifferentiation

theorem finite_index_bound_of_polynomial_conditions : NormalLevelSubgroup → laurent_arithmetic_geometry_condition → parametric_polynomial_definability → local_period_chart_definability → auxiliary_polynomial_bounds_definable → definable_bounded_parameter_condition := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := definable_bounded_exists K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      CoordinateDifferentiation.tensor_parameter_relations (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    definable_bounded_exists K (mul_le_small_rpow K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      CoordinateDifferentiation.tensor_parameter_relations (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        CoordinateDifferentiation.definable_exists_finite_coefficient_data K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨self_adjoint_lie_projection_reindex K (exists_computable_bound K w w') t, mul_le_small_rpow K (exists_computable_bound K w w') hE, mul_le_small_rpow K (exists_computable_bound K w w') hb, hm, mul_le_small_rpow K w' hc, mul_le_small_rpow K (exists_computable_bound K w w') hp,
            (coordinate_condition_comp K (exists_computable_bound K w w') hy :), (coordinate_condition_comp K (exists_computable_bound K w w') hτ :)⟩
  exact s

end SmoothHypersurfaces_1.EffectiveForm_1
