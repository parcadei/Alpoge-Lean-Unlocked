import P.LieRepresentationOfAdjointGeneration_M35830
import P.ProjectionSumSmulEqSelf_M13596
import P.BoundedLatticePairs_M83427
import P.LocalComponentLifting_M38144

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Filter Topology RealInnerProductSpace

structure SubmoduleLimitModel (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [matrix_family_bilinear_form : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] SubmoduleLimitModel.nm SubmoduleLimitModel.matrix_family_bilinear_form SubmoduleLimitModel.cp
def SubmoduleLimitModel.bou_100 {G : Type} [Group G] (R : SubmoduleLimitModel G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def bounded_product_principle (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def continuous_measure_condition_1 : Prop := bounded_product_principle fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def mv_polynomial_relation_condition : Prop := bounded_product_principle fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : SubmoduleLimitModel Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.bou_100 {α | α.1 ∈ Λ j} v} ∧ R.bou_100 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.bou_100 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.bou_100 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def irreducibility_polynomial_measure_condition : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : SubmoduleLimitModel Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.bou_100 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.bou_100 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def power_series_subspace_bound_transfer : Prop := ∀ (G : Type) [Group G] (R : SubmoduleLimitModel G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.bou_100 (Set.range x) u₀ → (∀ w, R.bou_100 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def product_locus_dimension_bound_1 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : SubmoduleLimitModel G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def torus_action_on_weight_vectors : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : transform_compatible n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : transform_compatible n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : IsHypersurfacePresentation) {r : ℕ} [Fact r.Prime]
def definable_of_reindexed_polynomials (Z : complex_coordinate_condition D.n ℚ_[r]) : transform_compatible D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure TypeARootRelations (Z : Fin 3 → Fin 3 → complex_coordinate_condition D.n ℚ_[r]) (a : complex_coordinate_condition D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (complex_coordinate_condition D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  operator_relations_of_anticommutation : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def continuous_measure_condition_15 : Prop := ∀ D₀, valuative_differential_condition D₀ → valuation_differential_condition_1 D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, valuative_differential_condition D → D.n ≤ n →
  bounded_presentation_embedding D₀ D ι X X → ∃ Z a, TypeARootRelations D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def intermediate_field_valuation_bound_7 : Prop := ∀ (D : IsHypersurfacePresentation) (r : ℕ) [Fact r.Prime] (S : Submonoid (transform_compatible D.n ℚ_[r])) (N : Set (complex_coordinate_condition D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], definable_of_reindexed_polynomials D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.ProductFieldAutomorphism D.L g → E.rational_matrix_point_condition ε g 1 → g ∈ closure (S : Set (transform_compatible D.n ℚ_[r]))
def analytic_continuity_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) (τ : transform_compatible D.n ℚ), valuative_differential_condition D → 0 < M → D.OrderedFamilyIso D τ → (∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation τ x = x) → ¬ IsOfFinOrder τ →
  BoundedCentralizerWitness D ⊆ closure (bifiltration_and_deriv_compatibility_of_over '' Submonoid.closure (insert τ (pairing_condition_of_abs_det_le '' D.norm_kronecker_eq_mul M)))
def continuous_measure_condition_8 : Prop := prime_power_residue_ring → growth_subalgebra.valued_polynomial_condition_4 → analytic_continuity_criterion
def analytic_differential_condition_56 : Prop := ∀ (D : IsHypersurfacePresentation) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), valuative_differential_condition D → 3 < r → TypeARootRelations D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = definable_of_reindexed_polynomials D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = definable_of_reindexed_polynomials D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), ∃ g ∈ S, g.1 = E.complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ)) ∧
      BoundedCentralizerWitness D ⊆ closure (bifiltration_and_deriv_compatibility_of_over '' {α ∈ E.PeriodIsogenyData D r 3 | ∃ g ∈ S, g.1 = E.complex_linear_map_of_rational α})
def continuous_measure_condition_17 : Prop := torus_action_on_weight_vectors → intermediate_field_valuation_bound_7 → E.continuous_analytic_bound_1 → analytic_continuity_criterion → analytic_differential_condition_56
def padic_complex_absolute_value_condition : Prop := valuation_derivation_principle fun c D X => ∃ (p : ℕ → complex_coordinate_condition D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ i, 0 < m i ∧ SubspaceDivisorData D 1 (arithmeticAction_1 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, SubspaceDivisorData D 1 y (p i) → m i ≤ {γ ∈ D.norm_kronecker_eq_mul 3 | SubspaceDivisorData D c (arithmeticAction_1 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def continuous_measure_hypothesis : Prop := zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → differential_measure_condition → adjoint_differential_measure_condition → differential_integrality_property → continuous_measure_condition_1 → mv_polynomial_relation_condition → irreducibility_polynomial_measure_condition → power_series_subspace_bound_transfer → product_locus_dimension_bound_1 → torus_action_on_weight_vectors → continuous_measure_condition_15 → E.graded_fraction_analytic_polynomial_bound → analytic_differential_condition_56 → padic_complex_absolute_value_condition → coordinate_field_generation

structure PlaneCurveParametrizationData (D : IsHypersurfacePresentation) (J : complex_coordinate_condition D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → complex_coordinate_condition D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  exists_finite_valuation_cover_2 : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.exists_rational_intertwiner_of_weight_vanishing D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def invariant_measure_condition_1 : Prop := ∀ D J m (A : transform_compatible m ℤ) e f, PlaneCurveParametrizationData D J A e f → ∃ e' f', PlaneCurveParametrizationData D J A e' f' ∧
  ∀ i, ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ e' i = 0 ∨ ad D.L ℂ (block_mem_lie_algebra_iff J) *ᵥ e' i = I • e' i
def hypersurface_transform_condition (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ BoundedCentralizerWitness D, ∀ w ∈ W, analytic_on_complex_ball.G.lie_representation_of_adjoint_generation (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, analytic_on_complex_ball.G.lie_representation_of_adjoint_generation (Fin m) (g.map ofReal) *ᵥ w ∈ W
def ideal_factorization_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (q : ℕ), D.OrderedFamilyIso D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → hypersurface_transform_condition D (bifiltration_and_deriv_compatibility_of_over α)
def period_tuple_condition : Prop := ∀ D J m (A : transform_compatible m ℤ) e f, PlaneCurveParametrizationData D J A e f → ∀ g, differential_height_family_condition D g → hypersurface_transform_condition D g → g ∈ BoundedCentralizerWitness D
def continuous_measure_criterion : Prop := prime_power_residue_ring → ideal_factorization_condition_1
def period_tuple_condition_of_height_data : Prop := prime_power_residue_ring → invariant_measure_condition_1 → period_tuple_condition

end finite_scale_index.polynomial_differentiation_condition_1
