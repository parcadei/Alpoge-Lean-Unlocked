import P.MapAevalEqZeroOfKerLe_M05219
import P.MollifySupportAndFderiv_M57039

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData complex_family_growth exists_uniform_residue_bound)
open SiegelGeometry.F (exists_valuation_comparison_family complex_point_set Alg_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PeriodDomainRepresentation
variable {g r : ℕ} {B : PeriodDomainRepresentation g}
def aeval_preserves_congruence (γ : SiegelGeometry.GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n) (x : B.P r) : B.P r := (SiegelGeometry.arithmeticAction_1 γ.1 x.1, arithmeticAction_1 δ x.2)
def smooth_transition_chain_rule (x : B.P r) : is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (is_admissible_matrix.zpow_mul_mem_padic_int_iff x.1) (B.D.co B.D.y₀ x.2)
def sum_eval_partial_derivatives (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => smooth_transition_chain_rule (β t)) Δ 0}
def CompatibleValuationFamily (P : matrix_transformation_group B.E.n) (a : B.D.CompactDomainData) (c : ℝ) (x : B.P r) : Prop := is_admissible_matrix.period_matrix_bound_3 c x.1 ∧ x.2 ∈ a.set ∧ B.E.CompatibleValuationFamily P c (B.image_kernel_factorizations x)
def up (B : PeriodDomainRepresentation g) {E' : IsHypersurfacePresentation} {e' : Fin B.LieDirectSumDecomposition.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : fib_100.analytic_polynomial_principle e') : PeriodDomainRepresentation g := ⟨B.E, B.LieDirectSumDecomposition, E', B.ρ, B.π, e', B.real_bound_of_theta_relations, h⟩
def EvenHeightInequalities (l : B.L r) (h_arg_4013 : SiegelGeometry.Lie (g + r)) (t : complex_coordinate_condition B.E.n ℤ) (x : B.P r) (x' : WittCoordinateLift (g + r) × complex_coordinate_condition B.E.n ℝ) : Prop :=
  lie_subspace_compatible l x ∧ x'.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ is_admissible_matrix.SmallRangeSequence h_arg_4013 x'.1 ∧ x'.2 ∈ B.E.analytic_sequence_of_auxiliary_hypotheses l.2 (B.image_kernel_factorizations x) ∧ fib_100.ComplexVectorPairData B.E l.2 t x'.2
end PeriodDomainRepresentation
def uniform_hypersurface_condition (Q : ∀ (g _r : ℕ), PeriodDomainRepresentation g → Prop) : Prop := ∀ g r B, Q g r B

def valued_extension_condition_7 : Prop := ∀ g (D : IsHypersurfacePresentation), ∃ B : PeriodDomainRepresentation g, B.D = D
def form_zero_locus_characterization : Prop := fib_100.universal_height_condition fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : SiegelGeometry.Lie g, SiegelGeometry.upper_half_plane_condition_1 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ SiegelGeometry.exi_130 g, D.subobject_of_weighted_submodule (π τ) = (SiegelGeometry.subobject_of_weighted_submodule τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : SiegelGeometry.Lie g, SiegelGeometry.upper_half_plane_condition_1 𝔥 →
    (SiegelGeometry.lie_subspace_compatible 𝔥 τ ↔ D.lie_subspace_compatible (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔥 τ = D.analytic_sequence_of_auxiliary_hypotheses (𝔥.toSubmodule.comap ρ) (π τ) ∧
      SiegelGeometry.dyadic_quadratic_valuation_bound 𝔥 τ = D.dyadic_quadratic_valuation_bound (𝔥.toSubmodule.comap ρ) (π τ)
def hypersurface_action_compatibility : Prop := uniform_hypersurface_condition fun g r B => (∀ γ, is_admissible_matrix.laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∃ η, finite_scale_index.real_matrix_condition B.E.L B.E.y₀ η ∧
    (SiegelGeometry.congruent_at_prime 3 (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1) 1 ∨ SiegelGeometry.congruent_at_prime 3 (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1) (-1) → η ∈ B.E.norm_kronecker_eq_mul 3) ∧
    (∀ x ∈ B.X r, aeval_preserves_congruence γ δ x ∈ B.X r ∧ B.image_kernel_factorizations (aeval_preserves_congruence γ δ x) = arithmeticAction_1 η (B.image_kernel_factorizations x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, SiegelGeometry.RationalAndLocalMatrixData (SiegelGeometry.exists_derivation_over_algebraic_extension γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (inv_height_bound_iff_mul_mem η).mulVecLin ∧ (∀ N, PolynomialExpressionBound l N → PolynomialExpressionBound l' N) ∧ ∀ x, lie_subspace_compatible l x → lie_subspace_compatible l' (aeval_preserves_congruence γ δ x) ∧
        (SmallRangeSequence l x → SmallRangeSequence l' (aeval_preserves_congruence γ δ x)) ∧ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x = analytic_sequence_of_auxiliary_hypotheses l' (aeval_preserves_congruence γ δ x) ∧ dyadic_quadratic_valuation_bound l' (aeval_preserves_congruence γ δ x) = dyadic_quadratic_valuation_bound l x ∧
        ∀ 𝔲, l = witt_lie_lift 𝔲 x → l' = witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ x)) ∧
  ∀ η ∈ B.E.norm_kronecker_eq_mul 3, ∃ γ : SiegelGeometry.GermExpressionBound (g + r), is_admissible_matrix.laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, ∀ x ∈ B.X r, B.image_kernel_factorizations (aeval_preserves_congruence γ δ x) = arithmeticAction_1 η (B.image_kernel_factorizations x)
def uniform_finite_valuation_pair_cover : Prop := uniform_hypersurface_condition fun _ r B => ∃ (c : ℝ) (F : Set (matrix_transformation_group B.E.n × B.D.CompactDomainData)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, is_admissible_matrix.laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, ∃ p ∈ F, CompatibleValuationFamily p.1 p.2 c (aeval_preserves_congruence γ δ x)
def period_subspace_preimage_closed : Prop := period_representation_condition fun _ r _ _ B _ _ θ => ∀ W, fib_100.SubspaceDivisorData B.E 3 W → SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) {x ∈ B.X r | B.image_kernel_factorizations x ∈ W}
def even_theta_bound (S : DerivationEmbeddingInvariance) : Prop := period_coordinate_condition_1 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ x x') ∧ ∀ x', SiegelGeometry.F.FilteredMatrixExpansion (B.X r) θ σ x x' → ∃ u, (S.C B.E).GaloisLevelCompatibility σ (B.image_kernel_factorizations x) (B.image_kernel_factorizations x') u

def analytic_regularity_hypothesis_3 : Prop := uniform_hypersurface_condition fun g r B => (∀ 𝔲, is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 → ∀ x ∈ B.X r, SmallRangeSequence (witt_lie_lift 𝔲 x) x ∧ lie_subspace_compatible (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ∧
    dyadic_quadratic_valuation_bound (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 x) x + SiegelGeometry.sd (is_admissible_matrix.local_component_lifting x.1) = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift 𝔲 x.1) x.1 + B.E.sd (B.image_kernel_factorizations x)) ∧
  ∀ (l : B.L r) x, (SmallRangeSequence l x → lie_subspace_compatible l x ∧ ∀ z, z ∈ analytic_sequence_of_auxiliary_hypotheses l x ↔ SmallRangeSequence l z) ∧ (lie_subspace_compatible l x → x ∈ analytic_sequence_of_auxiliary_hypotheses l x ∧ analytic_sequence_of_auxiliary_hypotheses l x ⊆ B.X r ∧
    (∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, lie_subspace_compatible l z ∧ analytic_sequence_of_auxiliary_hypotheses l z = analytic_sequence_of_auxiliary_hypotheses l x ∧ dyadic_quadratic_valuation_bound l z = dyadic_quadratic_valuation_bound l x ∧ ∀ 𝔲, is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 →
      dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 z) z + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 x) x ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 x) x + dyadic_quadratic_valuation_bound l x) ∧
    ∀ k, lie_subspace_compatible k x → lie_subspace_compatible (l ⊓ k) x ∧ analytic_sequence_of_auxiliary_hypotheses (l ⊓ k) x = analytic_sequence_of_auxiliary_hypotheses l x ∩ analytic_sequence_of_auxiliary_hypotheses k x ∧ dyadic_quadratic_valuation_bound (l ⊓ k) x ≤ dyadic_quadratic_valuation_bound l x ∧
      (analytic_sequence_of_auxiliary_hypotheses l x ⊆ analytic_sequence_of_auxiliary_hypotheses k x ↔ dyadic_quadratic_valuation_bound l x ≤ dyadic_quadratic_valuation_bound (l ⊓ k) x))
def analytic_hypothesis_2 : Prop := uniform_hypersurface_condition fun g r B => ∀ (l : B.L r) x, lie_subspace_compatible l x → (∃ (Ω : Set (Fin (dyadic_quadratic_valuation_bound l x) → ℂ)) (Φ : (Fin (dyadic_quadratic_valuation_bound l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = analytic_sequence_of_auxiliary_hypotheses l x ∧ AnalyticOnNhd ℂ (fun w => smooth_transition_chain_rule (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => smooth_transition_chain_rule (Φ w)) w)) ∧
    ∃ (Ξ : Fin (dyadic_quadratic_valuation_bound l x) → WittCoordinateLift (g + r)) (b : Fin (dyadic_quadratic_valuation_bound l x) → complex_coordinate_condition B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : WittCoordinateLift (g + r), k.det ≠ 0 ∧ SiegelGeometry.stacked_period_matrix z.1 * k = is_admissible_matrix.exists_homogeneous_of_bounded_polynomial x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses l x) x) = dyadic_quadratic_valuation_bound l x ∧ (∀ k, lie_subspace_compatible k x → sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses (l ⊓ k) x) x = sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses l x) x ⊓ sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, eval (smooth_transition_chain_rule z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (smooth_transition_chain_rule x + t • Δ) P) 0 = 0) → Δ ∈ sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses l x) x
def relation_witness_polynomial_condition : Prop := uniform_hypersurface_condition fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => smooth_transition_chain_rule (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, lie_subspace_compatible l x ∧ Z = analytic_sequence_of_auxiliary_hypotheses l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def polynomial_analytic_regularity : Prop := uniform_hypersurface_condition fun g r B => (∀ (l : B.L r) x, lie_subspace_compatible l x → ∃ N, PolynomialExpressionBound l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, CompatibleValuationFamily P a c x → PolynomialExpressionBound l N → (SmallRangeSequence l x → l ∈ 𝒩) ∧ (lie_subspace_compatible l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ lie_subspace_compatible l' x ∧
    is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l'.1 x.1 = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ ∀ 𝔲, is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l'.1)
def uniform_second_coordinate_uniqueness : Prop := uniform_hypersurface_condition fun g r B => ∀ (E' : IsHypersurfacePresentation) e' (h : fib_100.analytic_polynomial_principle (E := E') e') (l : B.L r) 𝔮 h_arg_4013 𝔲 admissible_subobject t (x : B.P r) (x' : (B.up h).P r),
  is_admissible_matrix.LieSubalgebraReduction 𝔮 l.1 h_arg_4013 admissible_subobject → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → is_admissible_matrix.SmallRangeSequence 𝔮 x.1 → EvenHeightInequalities l h_arg_4013 t x x' →
    dyadic_quadratic_valuation_bound (witt_lie_lift admissible_subobject x') x' + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 x) x = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 x) x + Module.finrank ℚ admissible_subobject ∧
    B.E.sd x'.2 + B.E.dyadic_quadratic_valuation_bound (l.2 ⊓ B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x)) (B.image_kernel_factorizations x) = B.E.sd (B.image_kernel_factorizations x) ∧ ∀ x'', EvenHeightInequalities l h_arg_4013 t x x'' → x''.2 = x'.2
def dyadic_bound_prod_subadditivity : Prop := uniform_hypersurface_condition fun _ r B => ∀ (l : B.L r) x (k : RootCorootAxioms B.D.n), lie_subspace_compatible l x → (∀ a, a ∈ k ↔ fib_100.thi_100 B.e 0 a ∈ l.2) →
  B.D.lie_subspace_compatible k x.2 ∧ dyadic_quadratic_valuation_bound l x ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound l.1 x.1 + B.D.dyadic_quadratic_valuation_bound k x.2

def arithmetic_degree_bound_at_level : Prop := period_representation_condition fun g r M 𝔲 B _ _ θ => ∀ V (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (x : ℂ → B.P r), SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) V → PowerSeriesIntegralModel x →
  (x 0).1 ∈ Z.Pol_101 → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)) →
    SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V (x 0)
def indexed_regular_condition : Prop := period_representation_condition fun _ r M 𝔲 B _ _ θ => ∀ V, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) V → ∀ p ∈ V,
  ¬ SiegelGeometry.F.theta_locus_at (B.X r) θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p → is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_set_point_condition 𝔲 {T | (T, p.2) ∈ V} p.1
def analytic_coordinate_hypothesis : Prop := uniform_hypersurface_condition fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, CompatibleValuationFamily P a c p ∧ SmallRangeSequence (l p) p ∧ PolynomialExpressionBound (l p) N ∧ ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ analytic_sequence_of_auxiliary_hypotheses (l p') p' ∧ ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, lie_subspace_compatible k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses k p) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (k ⊓ l p') p) fun t => smooth_transition_chain_rule (x t)

def uniform_representation_condition (Q : ∀ (g r M : ℕ) (𝔲 : is_admissible_matrix.Sub r) (_ : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ], (complex_coordinate_condition B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  is_admissible_matrix.IntegralMatrixHypotheses fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def segment_estimate_of_transverse_separation : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 h_arg_14064,
  SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → SiegelGeometry.F.ProjectiveImageCriterion X' θ' h_arg_14064 → (∃ h_arg_5019, SiegelGeometry.F.ProjectiveImageCriterion (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) h_arg_5019) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (SiegelGeometry.F.Closed_1 (X ×ˢ X') (complex_point_set (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, is_admissible_matrix.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def arithmetic_height_compatibility : Prop := uniform_representation_condition fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, SiegelGeometry.F.Closed_1 (B.X r) (complex_point_set (exists_generators_with_coordinate_ratios 𝒟.θ θ) K) W ↔
      SiegelGeometry.F.Closed_1 (B.X r) (complex_point_set (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) K) W ∧ ∀ x ∈ W, analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) ≤ is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) ∧
      is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) ≤ is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ⊆ SiegelGeometry.F.exists_column_choice_for_det_product (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) K x →
        is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ x) = is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, is_admissible_matrix.laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, SiegelGeometry.F.SubspaceCorrespondence (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x
def infinite_place_polynomial_bound_1 : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ r (𝔩 : SiegelGeometry.Lie (g + r)) T, is_admissible_matrix.lie_subspace_compatible 𝔩 T →
  SiegelGeometry.F.Closed_1 (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (exists_valuation_comparison_family (is_admissible_matrix.co M)) (SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T))
def analytic_polynomial_condition_11 : Prop := uniform_hypersurface_condition fun _ r B => ∀ M (l : B.L r) x, 0 < M → lie_subspace_compatible l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion _ r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, Z = aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (analytic_sequence_of_auxiliary_hypotheses l x ∩ K)
def infinite_place_height_bound : Prop := uniform_representation_condition fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, lie_subspace_compatible l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, is_admissible_matrix.exi_111 K (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) ≤ dyadic_quadratic_valuation_bound l x
def valuation_condition_of_polynomial_system : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → analytic_hypothesis_2 → arithmetic_height_compatibility → analytic_polynomial_condition_11 → infinite_place_height_bound → arithmetic_polynomial_degree_condition_2
def closure_of_points_with_constrained_ratios : Prop := uniform_hypersurface_condition fun g r B => ∀ M c 𝒯, is_admissible_matrix.Num_100 g M c 𝒯 → ∀ (l : B.L r) x, SmallRangeSequence l x →
  x ∈ closure {z ∈ analytic_sequence_of_auxiliary_hypotheses l x | (∀ c₀ k, is_admissible_matrix.co M z.1 k / is_admissible_matrix.co M z.1 c₀ ∈ Alg_100) ∧ B.D.complex_matrix_function_condition z.2}
def analytic_polynomial_hypothesis_9 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M y, 0 < M → 3 ∣ M → D.complex_matrix_function_condition y → ∀ i j, C.θ M y i / C.θ M y j ∈ Alg_100
def even_theta_relations_of_bounds : Prop := unlikely_intersection_height_bound_3 → hypersurface_action_compatibility → uniform_finite_valuation_pair_cover → analytic_regularity_hypothesis_3 → analytic_hypothesis_2 → relation_witness_polynomial_condition → polynomial_analytic_regularity → arithmetic_degree_compatibility → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → closure_of_points_with_constrained_ratios → analytic_polynomial_hypothesis_9 → ∀ S, even_theta_bound S → even_theta_relations_hold S

def LieFactorIsomorphism {g r : ℕ} (B B' : PeriodDomainRepresentation g) {E₂ : IsHypersurfacePresentation} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : SiegelGeometry.Lie ((g + g) + (r + r))) (G : RootCorootAxioms E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound x.1 x'.1) ∧ E₂.SmallRangeSequence G (fib_100.thi_100 e₂ (B.image_kernel_factorizations x) (B'.image_kernel_factorizations x'))
def filtration_integrability_condition_1 : Prop := ∀ g r (B B' : PeriodDomainRepresentation g) (B₂ : PeriodDomainRepresentation (g + g)) e (E₂ : IsHypersurfacePresentation) e₂, fib_100.analytic_polynomial_principle (E := B₂.D) e → fib_100.analytic_polynomial_principle (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', lie_subspace_compatible k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (is_admissible_matrix.polynomial_sum_bound x.1 z.1, fib_100.thi_100 e x.2 z.2)
    lie_subspace_compatible k₂ (j x') ∧ analytic_sequence_of_auxiliary_hypotheses k₂ (j x') = j '' analytic_sequence_of_auxiliary_hypotheses k x' ∧ dyadic_quadratic_valuation_bound k₂ (j x') = dyadic_quadratic_valuation_bound k x') ∧ ∃ c : ℕ,
  ∀ G : RootCorootAxioms E₂.n, ∃ U : RootCorootAxioms B₂.E.n, (∀ N y, E₂.lie_subspace_compatible G y → E₂.subalgebra_compatibility G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.subalgebra_compatibility U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), SmallRangeSequence (B := B₂) (𝔥, U) (is_admissible_matrix.polynomial_sum_bound x.1 x'.1, fib_100.thi_100 e x.2 x'.2) ↔ LieFactorIsomorphism B B' e₂ 𝔥 G x x'
def theta_uniformity : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => 3 ∣ M → ∀ r 𝔲 h_arg_533 (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (h_arg_11444 : is_admissible_matrix.dist_le_of_observable_family_close g r M h_arg_533) (B B' : PeriodDomainRepresentation g) (E₂ : IsHypersurfacePresentation) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition B'.D.n ℝ → κ' → ℂ) 𝒯 h_arg_14064 (K : Subfield ℂ),
  fib_100.analytic_polynomial_principle (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' h_arg_14064 → Alg_100 ≤ K → (∀ y, B.D.complex_matrix_function_condition y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.complex_matrix_function_condition y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, is_admissible_matrix.SmallRangeSequence 𝔥 Y → ∃ T T', Y = is_admissible_matrix.polynomial_sum_bound T T' ∧
    ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g h_arg_533) T', is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound Z Z')) →
  SiegelGeometry.F.Closed_1 (B.X r ×ˢ B'.X r) (complex_point_set (fun x (i : _ × _) => exists_generators_with_coordinate_ratios 𝒟.θ θ x.1 i.1 * exists_generators_with_coordinate_ratios h_arg_11444.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ mem_of_iterate_smul_relation M {p.1}, ∃ z' ∈ mem_of_iterate_smul_relation M {p.2}, LieFactorIsomorphism B B' e₂ 𝔥 G z z'}
def infinite_place_polynomial_bound : Prop := valued_extension_condition_7 → hypersurface_action_compatibility → uniform_finite_valuation_pair_cover → analytic_regularity_hypothesis_3 → relation_witness_polynomial_condition → arithmetic_degree_compatibility → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → filtration_integrability_condition_1 → arithmetic_degree_bound_at_level → analytic_coordinate_hypothesis → arithmetic_height_bound_at_level ∧ infinite_place_coefficient_bound

structure FiniteRelationWitnesses (g M : ℕ) where
  r : ℕ
  𝔲 : is_admissible_matrix.Sub r
  𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲
  B : PeriodDomainRepresentation g
section
variable (S : DerivationEmbeddingInvariance) {g M : ℕ} (a : FiniteRelationWitnesses g M)
abbrev FiniteRelationWitnesses.θ := exists_generators_with_coordinate_ratios a.𝒟.θ ((S.C a.B.D).θ M)
def FiniteRelationWitnesses.OrthogonalIdempotentDecomposition (c : ℕ) (p : a.B.P a.r) : Prop := is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_period_condition a.𝔲 c p.1 ∨ H.projective_point_field_condition a.B.D p.2 c
structure IsQuasiperiodicLift where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : SiegelGeometry.F.ProjectiveImageCriterion (a.B.X a.r) (a.θ S) 𝒯
  spec : SiegelGeometry.F.Spec (a.B.X a.r) (a.θ S) (is_subalgebra_orbit_image M a.𝔲) (map_aeval_eq_zero_of_ker_le M a.𝔲) (BoundedCoefficientFamily M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : SiegelGeometry.F.DistinctProjectiveOrbit (a.B.X a.r) (a.θ S) (map_aeval_eq_zero_of_ker_le M a.𝔲) (BoundedCoefficientFamily M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → SiegelGeometry.F.Closed_1 (a.B.X a.r) (complex_point_set (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    SiegelGeometry.F.complex_polynomial_ideal_degree_condition K d (a.θ S p) → ¬ SiegelGeometry.F.theta_locus_at (a.B.X a.r) (a.θ S) (map_aeval_eq_zero_of_ker_le M a.𝔲) V p → BoundedCoefficientFamily M (map_aeval_eq_zero_of_ker_le M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ SiegelGeometry.F.FilteredMatrixExpansion (a.B.X a.r) (a.θ S) σ p p' ∧ a.OrthogonalIdempotentDecomposition c p'
variable {S a}
def IsQuasiperiodicLift.map_aeval_eq_zero_of_ker_le (f : IsQuasiperiodicLift S a) : IndexedLocus := ⟨_, _, _, _, _, _, _, _, _, a.OrthogonalIdempotentDecomposition, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def uniform_local_cover_condition (Q : ∀ (S : DerivationEmbeddingInvariance) (g M : ℕ), (∀ a : FiniteRelationWitnesses g M, IsQuasiperiodicLift S a) → FiniteRelationWitnesses g M → Prop) : Prop :=
  ∀ (S : DerivationEmbeddingInvariance) g, SiegelGeometry.ThresholdIndexedPath fun M => 3 ∣ M → ∀ f a, Q S g M f a
def lie_relation_dimension_compatibility : Prop := uniform_local_cover_condition fun _ g M f a => ∀ (l : a.B.L a.r) x₀, lie_subspace_compatible l x₀ → is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ l.1 →
  ∃ 𝔮 h_arg_4013 admissible_subobject analytic_matrix_bounds t, ∃ (E' : IsHypersurfacePresentation), ∃ e', ∃ h : fib_100.analytic_polynomial_principle (E := E') e', is_admissible_matrix.LieSubalgebraReduction 𝔮 l.1 h_arg_4013 admissible_subobject ∧
    (∀ x, lie_subspace_compatible l x → is_admissible_matrix.SmallRangeSequence 𝔮 x.1 ∧ dyadic_quadratic_valuation_bound l x = dyadic_quadratic_valuation_bound l x₀ ∧ ∃ x', EvenHeightInequalities l h_arg_4013 t x x') ∧
    ∃ R : (f a).map_aeval_eq_zero_of_ker_le.Bou_100 (f ⟨a.r, admissible_subobject, analytic_matrix_bounds, a.B.up h⟩).map_aeval_eq_zero_of_ker_le, R.lam + Module.finrank ℚ a.𝔲 = dyadic_quadratic_valuation_bound l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ mem_of_iterate_smul_relation M {p}, ∃ x' ∈ mem_of_iterate_smul_relation (B := a.B.up h) M {p'}, EvenHeightInequalities l h_arg_4013 t x x'
def analytic_coordinate_bound_1 : Prop := uniform_local_cover_condition fun _ _ _ f a => tripotent_analytic_subfield_condition (fun a => (f a).map_aeval_eq_zero_of_ker_le) a
def uniform_galois_correspondence_growth : Prop := uniform_local_cover_condition fun _ _ _ f a => galois_equivariant_correspondence_growth (fun a => (f a).map_aeval_eq_zero_of_ker_le) a
def chart_matrix_regularity : Prop := uniform_local_cover_condition fun _ _ _ f a => matrix_regularity (fun a => (f a).map_aeval_eq_zero_of_ker_le) a
def infinite_place_bound_condition_2 : Prop := period_representation_condition fun _ r M 𝔲 B _ _ θ => SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family θ) (period_function_space_2 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def analytic_substitution_condition_1 : Prop := hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → uniform_second_coordinate_uniqueness → arithmetic_polynomial_degree_condition_2 → infinite_place_bound_condition_2 → least_period_space_of_closed_set → lie_relation_dimension_compatibility → analytic_coordinate_bound_1
def analytic_relation_of_even_theta_bounds : Prop := unlikely_intersection_height_bound_3 → hypersurface_action_compatibility → uniform_finite_valuation_pair_cover → analytic_regularity_hypothesis_3 → polynomial_analytic_regularity → uniform_second_coordinate_uniqueness → arithmetic_polynomial_degree_condition_2 → (∀ S, even_theta_bound S) → lie_relation_dimension_compatibility → uniform_galois_correspondence_growth
def chart_regularity_of_extension_and_degree : Prop := analytic_regularity_hypothesis_3 → segment_estimate_of_transverse_separation → arithmetic_height_compatibility → arithmetic_polynomial_degree_condition_2 → chart_matrix_regularity
def correspondence_growth_of_chart_regularity : Prop := bounded_hypersurface_condition_2 → analytic_coordinate_field_condition → analytic_coordinate_bound_1 → uniform_galois_correspondence_growth → chart_matrix_regularity → correspondence_growth_condition
end ArithmeticMatrix
