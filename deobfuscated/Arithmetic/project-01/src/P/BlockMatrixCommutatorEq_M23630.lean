import P.ExistsUniversalSupportPolynomial_M62707
import P.ExistsMaximalIdealOfValuation_M89655
import P.PrimeIdealMatrixLift_M28844

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.C.binary_cubic_value_1
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 ProjectiveVarieties_1.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → is_polynomial_map N ℂ) (χ : is_polynomial_map r ℂ) (a₀ : is_polynomial_map N ℂ) (a : Fin r → is_polynomial_map N ℂ) (f : Fin N → is_polynomial_map r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def EtaleSolution : Prop := WittCoordinateLift G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def witt_lift_compatibility_1 : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def has_normalized_inverse_data : Prop := χ ≠ 0 ∧ GeneratedFunctionAlgebra Z k χ ∧ (a₀.IsHomogeneous e ∧ GeneratedFunctionAlgebra Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ GeneratedFunctionAlgebra Z' k (a o)) ∧ (∀ i, GeneratedFunctionAlgebra Z' k (f i)) ∧
  (∀ x t, EtaleSolution G a₀ a x t → witt_lift_compatibility_1 χ f x t) ∧ ∃ x t, EtaleSolution G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def differential_field_condition_11 : Prop := ∃ (a : Fin r → is_polynomial_map N ℂ) (f : Fin N → is_polynomial_map r ℂ), has_normalized_inverse_data Z Z' e k G χ a₀ a f
end

structure IrreducibleChartCriterion (Γ : BoundedCoefficientFamily) {J : Γ.α → Type} [∀ z, period_endomorphism_algebra (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → is_polynomial_map (N z) ℂ) : Prop where
  t : SelfAdjointLieProjection Γ J
  N : GeometricallyPrimeLinearPresentation Γ N
  r : GeometricallyPrimeLinearPresentation Γ r
  e : GeometricallyPrimeLinearPresentation Γ e
  k : GeometricallyPrimeLinearPresentation Γ k
  Z : PolynomialExpressionBound Γ Z
  Z' : PolynomialExpressionBound Γ Z'
  G : InseparableResidueComparison Γ G

variable (K : NormalLevelSubgroup) (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) (pf : mv_polynomial_data_condition) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, period_endomorphism_algebra (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → is_polynomial_map (N z) ℂ}
  {χ : ∀ z, is_polynomial_map (r z) ℂ} {a₀ : ∀ z, is_polynomial_map (N z) ℂ} {a : ∀ z, Fin (r z) → is_polynomial_map (N z) ℂ} {f : ∀ z, Fin (N z) → is_polynomial_map (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem IrreducibleChartCriterion.exists_simple_lie_algebra_realization (h : IrreducibleChartCriterion Γ r e k Z Z' G) (w : DifferentialLieComparison Γ Δ σ) : IrreducibleChartCriterion Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨self_adjoint_lie_projection_reindex K w h.t, mul_le_small_rpow K w h.N, mul_le_small_rpow K w h.r, mul_le_small_rpow K w h.e, mul_le_small_rpow K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K w h.G :)⟩
include matrix_coordinate_polynomial_of_nondegenerate in
theorem split_frame_polynomial_bound (hN : GeometricallyPrimeLinearPresentation Γ N) (int_109 : PolynomialExpressionBound Γ Z) (h : complex_coordinate_families_condition Γ a₀) (hk : GeometricallyPrimeLinearPresentation Γ k) : (DefinableFormula Γ fun z => GeneratedFunctionAlgebra (Z z) (k z) (a₀ z)) ∧ (DefinableFormula Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ DefinableFormula Γ fun z => a₀ z = 0 :=
  ((matrix_coordinate_polynomial_of_nondegenerate.1 Γ _ (analytic_relation_fraction K hN)).2 Z a₀ k int_109 h hk).2
include pf
theorem ev (hN : GeometricallyPrimeLinearPresentation Γ N) (h : complex_coordinate_families_condition Γ a₀) (hx : complex_coordinate_condition Γ x) : IsTerm Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (analytic_relation_fraction K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem definable_eval_nonvanishing (h : IrreducibleChartCriterion Γ r e k Z Z' G) (hχ : complex_coordinate_families_condition Γ χ) (hf : InseparableResidueComparison Γ f) (hx : complex_coordinate_condition Γ x) (ht : complex_coordinate_condition Γ t) : (DefinableFormula Γ fun z => witt_lift_compatibility_1 (χ z) (f z) (x z) (t z)) ∧ DefinableFormula Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : complex_coordinate_condition Γ fun z i => eval (t z) (f z i) := coordinate_condition_of_hypersurfaces K fun _ _ w _ hi => ev K pf (mul_le_small_rpow K w h.r) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w hf hi) (coordinate_condition_comp K w ht :)
  exact ⟨ana_103 K (eq K (ev K pf h.r hχ ht) (adjoint_relation_of_comparison K Γ)) (definable_formula_forall_of_reindex K (pri_110 K (analytic_relation_fraction K h.N) (analytic_relation_fraction K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K w hx (hypersurface_presentation_fst_snd K hu).1 :) (is_term_of_coordinate_selection K w v (hypersurface_presentation_fst_snd K hu).2 :)) (exists_bounded_conjugate_cocharacter K (is_term_of_coordinate_selection K w hx (hypersurface_presentation_fst_snd K hu).2 :) (is_term_of_coordinate_selection K w v (hypersurface_presentation_fst_snd K hu).1 :))),
    FiniteChartIndices.hermitian_pairing_eq_twice_norm_sq K (analytic_relation_fraction K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => degree_sum_le_cubic_bound K (is_term_of_coordinate_selection K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem aeval_rational_section (h : IrreducibleChartCriterion Γ r e k Z Z' G) (h0 : complex_coordinate_families_condition Γ a₀) (ha : InseparableResidueComparison Γ a) (hx : complex_coordinate_condition Γ x) (ht : complex_coordinate_condition Γ t) : DefinableFormula Γ fun z => EtaleSolution (G z) (a₀ z) (a z) (x z) (t z) :=
  ana_103 K (ana_103 K (not_adjoint_spectral_of_saturation K (FiniteChartIndices.mem_zero_locus_iff K (analytic_relation_fraction K h.N) hx)) (definable_formula_forall_of_reindex K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (mul_le_small_rpow K w h.N) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w h.G hj) (coordinate_condition_comp K w hx :)) (adjoint_relation_of_comparison K _))) (ana_103 K (degree_sum_le_cubic_bound K (ev K pf h.N h0 hx))
      (definable_formula_forall_of_reindex K (analytic_relation_fraction K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (mul_le_small_rpow K w h.N) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w ha ho) (coordinate_condition_comp K w hx :)) (exists_bounded_conjugate_cocharacter K (matrix_tuple_value K w (ev K pf h.N h0 hx) :) (is_term_of_coordinate_selection K w ht ho :))))
include matrix_coordinate_polynomial_of_nondegenerate
theorem norm_sq_mul_pow_le_sum_of_squares (h : IrreducibleChartCriterion Γ r e k Z Z' G) (hχ : complex_coordinate_families_condition Γ χ) (h0 : complex_coordinate_families_condition Γ a₀) (ha : InseparableResidueComparison Γ a) (hf : InseparableResidueComparison Γ f) : DefinableFormula Γ fun z => has_normalized_inverse_data (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have determinant_product_equations_of_pos := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ GeneratedFunctionAlgebra (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    ana_103 K (split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate (mul_le_small_rpow K w h.N) (h.exists_simple_lie_algebra_realization K w).Z' (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w ha ho) (mul_le_small_rpow K w h.e)).2.1 (split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate (mul_le_small_rpow K w h.N) (h.exists_simple_lie_algebra_realization K w).Z' (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w ha ho) (mul_le_small_rpow K w h.k)).1
  have det_102 := definable_formula_forall_of_reindex K (analytic_relation_fraction K h.N) (Φ := fun z i => GeneratedFunctionAlgebra (Z' z) (k z) (f z i)) fun _ _ w _ hi => (split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate (mul_le_small_rpow K w h.r) (h.exists_simple_lie_algebra_realization K w).Z' (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w hf hi) (mul_le_small_rpow K w h.k)).1
  have dominates_ackermann_of_graded_generators := measure_estimate_of_continuous_graph K (analytic_relation_fraction K h.N) (Φ := fun z x => ∀ t, EtaleSolution (G z) (a₀ z) (a z) x t → witt_lift_compatibility_1 (χ z) (f z) x t) fun _ σ w x hx =>
    measure_estimate_of_continuous_graph K (analytic_relation_fraction K (mul_le_small_rpow K w h.r)) (Φ := fun b t => EtaleSolution (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → witt_lift_compatibility_1 (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := exists_computable_bound K w w'
      res_100 K (aeval_rational_section K pf (h.exists_simple_lie_algebra_realization K m) (coordinate_components_invariant_1 K m h0 :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m ha :) (coordinate_condition_comp K w' hx :) ht) (definable_eval_nonvanishing K pf (h.exists_simple_lie_algebra_realization K m) (coordinate_components_invariant_1 K m hχ :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m hf :) (coordinate_condition_comp K w' hx :) ht).1
  have inv_seven_mem_valuation_subring := definable_exists_coordinates K (analytic_relation_fraction K h.N) (Φ := fun z x => ∃ t, EtaleSolution (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    definable_exists_coordinates K (analytic_relation_fraction K (mul_le_small_rpow K w h.r)) (Φ := fun b t => EtaleSolution (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := exists_computable_bound K w w'
      ana_103 K (aeval_rational_section K pf (h.exists_simple_lie_algebra_realization K m) (coordinate_components_invariant_1 K m h0 :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m ha :) (coordinate_condition_comp K w' hx :) ht) (definable_eval_nonvanishing K pf (h.exists_simple_lie_algebra_realization K m) (coordinate_components_invariant_1 K m hχ :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m hf :) (coordinate_condition_comp K w' hx :) ht).2
  have c := split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate h.r h.Z hχ h.k
  have s := ana_103 K (not_adjoint_spectral_of_saturation K c.2.2) (ana_103 K c.1 (ana_103 K (ana_103 K (split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate h.N h.Z' h0 h.e).2.1 (split_frame_polynomial_bound K matrix_coordinate_polynomial_of_nondegenerate h.N h.Z' h0 h.k).1) (ana_103 K determinant_product_equations_of_pos (ana_103 K det_102 (ana_103 K dominates_ackermann_of_graded_generators inv_seven_mem_valuation_subring)))))
  exact s
theorem blm_100 (h : IrreducibleChartCriterion Γ r e k Z Z' G) (hχ : complex_coordinate_families_condition Γ χ) (h0 : complex_coordinate_families_condition Γ a₀) : DefinableFormula Γ fun z => differential_field_condition_11 (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := matrix_coordinate_polynomial_of_nondegenerate.2.2 Γ (fun z => Fin (r z)) (analytic_relation_fraction K h.r) N k (fun z a => ∃ f : Fin (N z) → is_polynomial_map (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      has_normalized_inverse_data (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    matrix_coordinate_polynomial_of_nondegenerate.2.2 Δ (fun b => Fin (N (σ b))) (analytic_relation_fraction K (mul_le_small_rpow K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => has_normalized_inverse_data (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (mul_le_small_rpow K w h.r) (mul_le_small_rpow K w h.k) fun _ _ _ w' hf =>
        norm_sq_mul_pow_le_sum_of_squares K matrix_coordinate_polynomial_of_nondegenerate pf (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (coordinate_components_invariant_1 K (exists_computable_bound K w w') hχ :) (coordinate_components_invariant_1 K (exists_computable_bound K w w') h0 :) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K w' ha :) hf
  exact symplectic_similitude_restriction s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem par_102 (h : IrreducibleChartCriterion Γ r e k Z Z' G) : DefinableFormula Γ fun z => ∃ (χ : is_polynomial_map (r z) ℂ) (a₀ : is_polynomial_map (N z) ℂ), differential_field_condition_11 (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := matrix_coordinate_polynomial_of_nondegenerate.2.2 Γ (fun _ => Unit) (self_adjoint_projection_unit K Γ) r k (fun z χ => ∃ a₀ : Unit → is_polynomial_map (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      differential_field_condition_11 (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    matrix_coordinate_polynomial_of_nondegenerate.2.2 Δ (fun _ => Unit) (self_adjoint_projection_unit K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => differential_field_condition_11 (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (mul_le_small_rpow K w h.N) (mul_le_small_rpow K w h.k) fun Θ _ _ w' h0 =>
        blm_100 K matrix_coordinate_polynomial_of_nondegenerate pf (h.exists_simple_lie_algebra_realization K (exists_computable_bound K w w')) (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K w' hχ (bounded_polynomial_projection Θ ()) :) (analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K h0 (bounded_polynomial_projection Θ ()) :)
  exact symplectic_similitude_restriction s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem prime_specialization_of_uniformizer (complex_differentiable_iff_antilinear_zero : parametric_polynomial_definability) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (symplectic_pairing_from_rows : SelfAdjointLieProjection Γ J) (hN : GeometricallyPrimeLinearPresentation Γ N) (hr : GeometricallyPrimeLinearPresentation Γ r) (hk : GeometricallyPrimeLinearPresentation Γ k) (hT : GeometricallyPrimeLinearPresentation Γ T) (hp : GeometricallyPrimeLinearPresentation Γ p)
    (hG : InseparableResidueComparison Γ G) (hy : complex_coordinate_condition Γ y) (hτ : complex_coordinate_condition Γ τ) : DefinableFormula Γ fun z => ∃ e ≤ k z, ∃ (χ : is_polynomial_map (r z) ℂ) (a₀ : is_polynomial_map (N z) ℂ),
      differential_field_condition_11 {s | EffectiveForm_1.Val (k z) (τ z) s} {s | NaturalScalarFamilyCondition (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : IrreducibleChartCriterion Γ r k k (fun z => {s | EffectiveForm_1.Val (k z) (τ z) s}) (fun z => {s | NaturalScalarFamilyCondition (k z) (y z) s}) G := ⟨symplectic_pairing_from_rows, hN, hr, hk, hk,
    PolynomialMatrices_5.rational_box_approximation_of_definable_1 K (Z := fun z => {s | EffectiveForm_1.Val (k z) (τ z) s}) fun Δ _ w c hc => ((complex_differentiable_iff_antilinear_zero Δ _ (self_adjoint_lie_projection_reindex K w (analytic_relation_fraction K hp) :) _ _ c (mul_le_small_rpow K w hk :) (coordinate_condition_comp K w hτ :) hc).1 :),
    PolynomialMatrices_5.rational_box_approximation_of_definable_1 K (Z := fun z => {s | NaturalScalarFamilyCondition (k z) (y z) s}) fun Δ _ w c hc => ((complex_differentiable_iff_antilinear_zero Δ _ (self_adjoint_lie_projection_reindex K w (analytic_relation_fraction K hT) :) _ _ c (mul_le_small_rpow K w hk :) (coordinate_condition_comp K w hy :) hc).2.2 :), hG⟩
  exact definable_bounded_exists K hk (Φ := fun z e => ∃ (χ : is_polynomial_map (r z) ℂ) (a₀ : is_polynomial_map (N z) ℂ), differential_field_condition_11 {s | EffectiveForm_1.Val (k z) (τ z) s} {s | NaturalScalarFamilyCondition (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.exists_simple_lie_algebra_realization K w
    par_102 K matrix_coordinate_polynomial_of_nondegenerate pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end ProjectiveVarieties_1.C.binary_cubic_value_1
