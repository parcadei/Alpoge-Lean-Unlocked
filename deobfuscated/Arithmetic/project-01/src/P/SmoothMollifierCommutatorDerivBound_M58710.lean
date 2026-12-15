import P.DerivationPlaceConditions_M11493
import P.ExistsUniformValuationBoundOfIsAlgebra_M90557

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialExpansion_7
open MvPolynomial Ana_100.A estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions
section
variable (K : NormalLevelSubgroup) {Γ Δ Θ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem smooth_mollifier_commutator_deriv_bound (s : DifferentialLieComparison Γ Δ σ) {τ : Θ.α → Δ.α} (t : DifferentialLieComparison Δ Θ τ) : DifferentialLieComparison Γ Θ fun b => σ (τ b) := com_124 K s t
theorem differential_lie_comparison_reindex (s : DifferentialLieComparison Γ Δ σ) {v : ∀ b, ι (σ b)} (h : IsHypersurfacePresentation Δ v) : DifferentialLieComparison (Γ.reindex_sigma_of_admissible ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem projection_option_family (t : SelfAdjointLieProjection Γ ι) (h : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) → Option (ι a) := ((K.prime_power_move_estimate Γ _ ι n).2.2.1 ((K.prime_power_move_estimate Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : complex_coordinate_condition Γ x) : complex_coordinate_condition (Γ.reindex_sigma_of_admissible κ) fun z i => x z.1 (z.2, i) := by
  have s := eq_of_pairing_eq_on_submodule K (Γ.reindex_sigma_of_admissible κ) fun z => ι z.1
  exact (is_term_of_coordinate_selection K (smooth_mollifier_commutator_deriv_bound K (eq_of_pairing_eq_on_submodule K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (bounded_bilinear_relation_complexity K (map_polynomial_coefficients_2 K s (is_hypersurface_presentation_snd K Γ κ)) (is_hypersurface_presentation_snd K (Γ.reindex_sigma_of_admissible κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ)
include t t'
theorem homogeneous_pullback_vanishing {P : ∀ a, κ a → PadicComplexValuation (ι a)} (p : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible κ) fun z => P z.1 z.2) : RationalBoxApproximation Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := stable_under_fiber_extension K Γ ι
  have s' := eq_of_pairing_eq_on_submodule K (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => κ z.1
  have q := coordinate_components_invariant_1 K (differential_lie_comparison_reindex K (smooth_mollifier_commutator_deriv_bound K s s') (is_hypersurface_presentation_snd K (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => κ z.1)) p
  have x := coordinate_condition_comp K s' (torsion_valuation_of_unit_order K Γ ι)
  have y := self_adjoint_lie_projection_reindex K (smooth_mollifier_commutator_deriv_bound K s s') t
  have z := eq K (flat_step_of_bounded_projectors K y q x) (adjoint_relation_of_comparison K _)
  exact (definable_forall_sigma K (self_adjoint_lie_projection_reindex K s t') z :)
theorem definable_formula_comp_1 (hn : GeometricallyPrimeLinearPresentation Γ n) (Φ : ∀ a, (κ a → PadicComplexValuation (ι a)) → Prop)
    (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ P : ∀ b, κ (σ b) → PadicComplexValuation (ι (σ b)), (complex_coordinate_families_condition (Δ.reindex_sigma_of_admissible fun b => κ (σ b)) fun z => P z.1 z.2) → DefinableFormula Δ fun b => Φ (σ b) (P b)) :
    DefinableFormula Γ fun a => ∃ P : κ a → PadicComplexValuation (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).1 n hn).1
  have s := stable_under_fiber_extension K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := smooth_mollifier_commutator_deriv_bound K s (eq_of_pairing_eq_on_submodule K (Γ.valuation_nat_eq_one_of_comap_eq fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.valuation_nat_eq_one_of_comap_eq fun a => κ a × (Fin (n a) → Option (ι a))) (torsion_valuation_of_unit_order K Γ _)
  have q := ((K.cont_diff_and_polynomial_of_linear_generators _ _ (self_adjoint_lie_projection_reindex K s' t)).1 _ (map_polynomial_coefficients_2 K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => coefficient_ratio_formula fun u => z.2 (k, u)) q
  refine symplectic_similitude_restriction (exists_complex_absolute_value K (pri_110 K t' (projection_option_family K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem finite_condition_of_prime_ideal : phase_coefficient_condition.polynomial_elimination_hypothesis := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (eq_of_pairing_eq_on_submodule K Γ fun _ => ℕ) _ (is_hypersurface_presentation_snd K Γ fun _ => ℕ)), fun κ _ _ Φ t' => definable_formula_comp_1 K t t' hn Φ, fun U Φ u h => ?_⟩
  exact symplectic_similitude_restriction (definable_formula_comp_1 K t (analytic_relation_fraction K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (ana_103 K (pS K s u) (homogeneous_pullback_vanishing K (self_adjoint_lie_projection_reindex K s t) (self_adjoint_lie_projection_reindex K s (analytic_relation_fraction K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end estimate_le_of_index_le.PolynomialExpansion_7
