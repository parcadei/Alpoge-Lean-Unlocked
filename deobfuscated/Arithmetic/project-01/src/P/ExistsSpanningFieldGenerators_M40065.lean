import P.InseparableResidueComparison_M45289
import P.ExistsMaximalIdealOfValuation_M89655

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20
attribute [local irreducible] point_lies_in_open row_100 WittCoordinateLift complex_coordinate_families_condition IsTerm DefinableFormula IsHypersurfacePresentation SelfAdjointLieProjection DifferentialLieComparison

theorem analytic_polynomial_hypothesis_1.polynomial_presentation_transfer (K : NormalLevelSubgroup) (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) {Γ : BoundedCoefficientFamily} {J : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] (t : SelfAdjointLieProjection Γ J) {N b : Γ.α → ℕ} (hN : GeometricallyPrimeLinearPresentation Γ N) (hb : GeometricallyPrimeLinearPresentation Γ b)
    (Φ : ∀ a, (J a → is_polynomial_map (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → is_polynomial_map (N (σ z)) ℂ), DifferentialLieComparison Γ Δ σ → InseparableResidueComparison Δ q → DefinableFormula Δ fun z => Φ (σ z) (q z)) :
    DefinableFormula Γ fun a => ∀ g : J a → is_polynomial_map (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := matrix_coordinate_polynomial_of_nondegenerate.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    ana_103 K (definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((matrix_coordinate_polynomial_of_nondegenerate.1 Θ (fun z => Fin (N (σ (τ z)))) (analytic_relation_fraction K (mul_le_small_rpow K (exists_computable_bound K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K Θ)
        (analytic_polynomial_hypothesis_1.exists_coordinate_slice_degree_lt_three K m' (G := q) hq hl :) (mul_le_small_rpow K (exists_computable_bound K m m') hb :)).2.2.1) (not_adjoint_spectral_of_saturation K (h Δ σ q m hq))
  exact symplectic_similitude_restriction (not_adjoint_spectral_of_saturation K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : NormalLevelSubgroup) (matrix_coordinate_polynomial_of_nondegenerate : mv_polynomial_relation_hypothesis) (pf : mv_polynomial_data_condition) {Γ : BoundedCoefficientFamily} {J : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] (t : SelfAdjointLieProjection Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → is_polynomial_map (N a) ℂ} (hN : GeometricallyPrimeLinearPresentation Γ N) (hG : InseparableResidueComparison Γ G)
include K t hN hG
include matrix_coordinate_polynomial_of_nondegenerate in
theorem analytic_polynomial_hypothesis_1.definable_forall_point_mem_open {J' : Γ.α → Type} [∀ a, period_endomorphism_algebra (J' a)] [∀ a, Fintype (J' a)] (t' : SelfAdjointLieProjection Γ J') (H : ∀ a, J' a → is_polynomial_map (N a) ℂ) (hH : InseparableResidueComparison Γ H) (he : GeometricallyPrimeLinearPresentation Γ e) :
    DefinableFormula Γ fun a => ∀ j, point_lies_in_open Set.univ (e a) (H a) (G a j) := by
  have m := eq_of_pairing_eq_on_submodule K Γ J
  have a1 := matrix_coordinate_polynomial_of_nondegenerate.2.1 (Γ.reindex_sigma_of_admissible J) (fun z => J' z.1) (self_adjoint_lie_projection_reindex K m t') (fun z => N z.1) (fun z => H z.1) (mul_le_small_rpow K m hN) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K _) (mul_le_small_rpow K m he) hG
  exact (definable_forall_sigma K t a1 :)
include matrix_coordinate_polynomial_of_nondegenerate pf in
theorem analytic_polynomial_hypothesis_1.independent_residue_weight (hc : GeometricallyPrimeLinearPresentation Γ c) (hd : GeometricallyPrimeLinearPresentation Γ d) (he : GeometricallyPrimeLinearPresentation Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : complex_coordinate_condition Γ x) (hι : IsHypersurfacePresentation Γ ι)
    (hκ : IsHypersurfacePresentation Γ κ) : DefinableFormula Γ fun a => eval (x a) (row_100 (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, point_lies_in_open Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := analytic_relation_fraction K hN
  have d1 := analytic_polynomial_hypothesis_1.hypersurface_presentation_inr K (J := J) (bounded_bilinear_relation_complexity K hι hκ)
  have p1 := analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := fun a => exists_character_of_lie_compatibility (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := degree_sum_le_cubic_bound K (flat_step_of_bounded_projectors K (x := x) y p1 hx)
  have s1 : InseparableResidueComparison Γ fun a => G a ∘ ι a := (analytic_polynomial_hypothesis_1.complexity_select_option K (G := G) hG hι :)
  have s2 : InseparableResidueComparison Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : is_polynomial_map (N a) ℂ) := (analytic_polynomial_hypothesis_1.exists_maximal_ideal_of_valuation K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (analytic_relation_fraction K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : is_polynomial_map (N a) ℂ)) s2
  have y2 := self_adjoint_lie_projection_sum K (analytic_relation_fraction K hc) (projection_option_family K y he)
  have a3 := analytic_polynomial_hypothesis_1.definable_forall_point_mem_open K matrix_coordinate_polynomial_of_nondegenerate t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (prime_linear_presentation_add K he hd)
  exact symplectic_similitude_restriction (ana_103 K p2 a3) fun a => and_congr (by rw [exists_character_of_lie_compatibility, Sum.elim_inr]) Iff.rfl
include matrix_coordinate_polynomial_of_nondegenerate pf in
theorem analytic_polynomial_hypothesis_1.analytic_reduction_of_algebraic_bounds (hc : GeometricallyPrimeLinearPresentation Γ c) (hd : GeometricallyPrimeLinearPresentation Γ d) (he : GeometricallyPrimeLinearPresentation Γ e) : DefinableFormula Γ fun z => bounded_polynomial_map_family (c z) (d z) (e z) (G z) := by
  have y := analytic_relation_fraction K hN
  refine analytic_polynomial_hypothesis_1.subring_mem_of_generators K y (S := fun a => {x | WittCoordinateLift (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (row_100 (G a) ι κ) ≠ 0 ∧ ∀ j, point_lies_in_open Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine analytic_polynomial_hypothesis_1.hermitian_pairing_eq_twice_norm_sq K (self_adjoint_lie_projection_reindex K m (projection_option_family K t hc)) fun Θ τ m₁ ι hι => analytic_polynomial_hypothesis_1.hermitian_pairing_eq_twice_norm_sq K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m₁) (projection_option_family K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := exists_computable_bound K (exists_computable_bound K m m₁) m₂
  have deformed_anticommutator := coordinate_condition_comp K (x := x) (exists_computable_bound K m₁ m₂) hx
  have ite_101 := map_polynomial_coefficients_2 K m₂ hι
  have g2 := analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K M (G := G) hG
  exact (analytic_polynomial_hypothesis_1.independent_residue_weight K matrix_coordinate_polynomial_of_nondegenerate pf (self_adjoint_lie_projection_reindex K M t) (G := fun z => G (σ (τ (ρ z)))) (mul_le_small_rpow K M hN) g2 (mul_le_small_rpow K M hc) (mul_le_small_rpow K M hd) (mul_le_small_rpow K M he) (x := fun z => x (τ (ρ z))) deformed_anticommutator ite_101 hκ :)
include matrix_coordinate_polynomial_of_nondegenerate pf in
theorem analytic_polynomial_hypothesis_1.exists_spanning_field_generators (hd : GeometricallyPrimeLinearPresentation Γ d) (he : GeometricallyPrimeLinearPresentation Γ e) : DefinableFormula Γ fun z => polynomial_map_degree_bounds (d z) (e z) (G z) := by
  have y := analytic_relation_fraction K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := analytic_polynomial_hypothesis_1.polynomial_presentation_transfer K matrix_coordinate_polynomial_of_nondegenerate y hN (prime_linear_presentation_add K he (algebraic_relation_of_cofinite_specializations 1)) (fun a g => (∀ x, WittCoordinateLift (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, WittCoordinateLift (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (analytic_polynomial_hypothesis_1.polynomial_expression_bound_map_of_monomials K (S := fun z => {x | WittCoordinateLift (G (σ z)) x}) (self_adjoint_lie_projection_reindex K m y) (pS K m (S := fun a => {x | WittCoordinateLift (G a) x}) s) (mul_le_small_rpow K m he) (g := q) hq :)
  have a2 := analytic_polynomial_hypothesis_1.polynomial_presentation_transfer K matrix_coordinate_polynomial_of_nondegenerate (self_adjoint_projection_unit K Γ) hN hd (fun a g => (∀ x, WittCoordinateLift (G a) x → eval x (g ()) = 0) → point_lies_in_open Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := analytic_polynomial_hypothesis_1.coordinate_field_of_presentation K (G := q) hq (bounded_polynomial_projection Δ ())
    have evr_100 := analytic_polynomial_hypothesis_1.exists_computable_phase_bound K (S := fun z => {x | WittCoordinateLift (G (σ z)) x}) (self_adjoint_lie_projection_reindex K m y) (pS K m (S := fun a => {x | WittCoordinateLift (G a) x}) s) q0
    have blm_100 := matrix_coordinate_polynomial_of_nondegenerate.2.1 Δ (fun z => J (σ z)) (self_adjoint_lie_projection_reindex K m t) (fun z => N (σ z)) (fun z => G (σ z)) (mul_le_small_rpow K m hN) (analytic_polynomial_hypothesis_1.coordinate_field_condition_reindex K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (analytic_polynomial_hypothesis_1.rational_box_approximation_univ_1 K Δ) (algebraic_relation_of_cofinite_specializations 0) q0
    exact (res_100 K evr_100 blm_100 :)
  have a0 := analytic_polynomial_hypothesis_1.frobenius_semilinear_generation K y (S := fun a => {x | WittCoordinateLift (G a) x}) s
  exact symplectic_similitude_restriction (ana_103 K a0 (ana_103 K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem polynomial_criterion_of_effective_level : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → definable_polynomial_family_and_degree_bounds := fun f matrix_coordinate_polynomial_of_nondegenerate pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨analytic_polynomial_hypothesis_1.analytic_reduction_of_algebraic_bounds f.toNormalLevelSubgroup matrix_coordinate_polynomial_of_nondegenerate pf t hN hG hc hd he, analytic_polynomial_hypothesis_1.exists_spanning_field_generators f.toNormalLevelSubgroup matrix_coordinate_polynomial_of_nondegenerate pf t hN hG hd he⟩

end ProjectiveVarieties_1.E
