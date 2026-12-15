import P.DifferentialHeightData_M06768
import P.ExistsColumnChoiceForDetProduct_M66384

set_option autoImplicit false
noncomputable section
namespace AnalyticExtension.SubspaceDivisorData
open Filter Topology Metric MvPolynomial ValuedFieldExtensions_6 IntermediateField

variable (S : DerivationEmbeddingInvariance ℂ)
def con_100 : Set (S.ι → ℂ) := {x | S.power_series_evaluation_condition x ∧ x ≠ 0}
def GradedFractionGenerators (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (con_100 S) ∧ ∃ C : ℝ, ∀ x ∈ con_100 S, S.cont_diff_at_complex_linear_apply x ∈ con_100 S ∧ G (S.cont_diff_at_complex_linear_apply x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def SplitInvariantFrame (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[con_100 S] χ z
def exists_quadratic_coordinate_data : Prop := ∀ S : DerivationEmbeddingInvariance ℂ, (∃ G, GradedFractionGenerators S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ con_100 S | eval x Δ ≠ 0} ∧ ∀ x ∈ con_100 S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ SplitInvariantFrame S χ (x ∘ Sum.inl)
structure AffineLieMorphism (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  exists_extension_matrix_data : 0 < π ∧ SubexponentialWeightedAction w A
  integral_of_derivation_valuation_bounds : Differentiable ℂ ψ ∧ SplitInvariantFrame S ψ 0 ∧ ∀ z, ψ z ∈ con_100 S ∧ S.cont_diff_at_complex_linear_apply^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.cont_diff_at_complex_linear_apply^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ SplitInvariantFrame S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def compact_domain_coordinate_bound : Prop := ∀ S : DerivationEmbeddingInvariance ℂ, ∀ h ∉ S.I, Nonempty (AffineLieMorphism S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : AffineLieMorphism S h) (G : (S.ι → ℂ) → ℝ)
def galois_double_theta_translate : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.witt_relation_condition y, ∃ b i, a = σ (y b i)}
structure AffineLieEmbedding where
  ι : galois_double_theta_translate y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  valuation_condition_at : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  exists_veronese_factorization : trdeg_of_independent_coordinate_polynomials (S.EvenAutomorphicFunctionConditions y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.EvenAutomorphicFunctionConditions y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  local_orbit_comparison : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ con_100 S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → SplitInvariantFrame S l.ψ z)) ∧ W ∩ con_100 S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.integral_of_derivation_valuation_bounds.2.2 z).1⟩ : con_100 S)) (Subtype.val ⁻¹' W)
def box_parametrization_principle (P : ∀ (S : DerivationEmbeddingInvariance ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : DerivationEmbeddingInvariance ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.NaturalScalarFamilyCondition Ω → S.valuation_sequence_condition y → P S Ω y
def algebraic_dependence_condition_2 : Prop := box_parametrization_principle fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : AffineLieMorphism S (h * g), ∃ l' : AffineLieMorphism S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (AffineLieEmbedding y l')
variable {y l} (e : AffineLieEmbedding y l)
def OrthogonalMatrixSplitting (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def int_102 : Set (Equiv.Perm (E S.n)) := {k | OrthogonalMatrixSplitting G e Set.univ k ∧ OrthogonalMatrixSplitting G e Set.univ k.symm}
def local_matrix_subgroup : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ int_102 G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def affine_embedding_principle (P : ∀ {S : DerivationEmbeddingInvariance ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : AffineLieMorphism S h},
    ((S.ι → ℂ) → ℝ) → AffineLieEmbedding y l → Prop) : Prop :=
  box_parametrization_principle fun S _ _ _ y => ∀ h (l : AffineLieMorphism S h) G (e : AffineLieEmbedding y l), GradedFractionGenerators S G → P G e
def substitution_intermediate_valuation_condition : Prop := affine_embedding_principle fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, OrthogonalMatrixSplitting G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ int_102 G e, k 0 = 0 → DifferentialHeightData l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ int_102 G e, ∃ k₀ ∈ int_102 G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ DifferentialHeightData l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def continuous_differential_condition_3 : Prop := affine_embedding_principle fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, OrthogonalMatrixSplitting G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ local_matrix_subgroup G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def theta_locus_cardinality_criterion : Prop := affine_embedding_principle fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.witt_relation_condition y, ∃ τ ∈ T, τ ∈ S.witt_relation_condition y ∧ ∃ k ∈ local_matrix_subgroup G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def special_locus_height_condition : Prop := box_parametrization_principle fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.EvenAutomorphicFunctionConditions y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.witt_relation_condition y
def even_theta_relations_of_bounds : Prop := exists_quadratic_coordinate_data → compact_domain_coordinate_bound → algebraic_dependence_condition_2 → substitution_intermediate_valuation_condition → continuous_differential_condition_3 → theta_locus_cardinality_criterion → special_locus_height_condition
def polynomial_method_condition : Prop := box_parametrization_principle fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.EvenAutomorphicFunctionConditions y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.witt_relation_condition y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ exists_intermediate_field_with_indep_generators (y 0) ⊆ F' ∧
  0 < (adjoin (S.EvenAutomorphicFunctionConditions y) (exists_intermediate_field_with_indep_generators (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.EvenAutomorphicFunctionConditions y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (trdeg_of_independent_coordinate_polynomials (S.EvenAutomorphicFunctionConditions y) (exists_intermediate_field_with_indep_generators (y 0)) ≠ 0 → ∃ a ∈ exists_intermediate_field_with_indep_generators (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def number_field_valuation_condition_20 : Prop := exists_quadratic_coordinate_data → compact_domain_coordinate_bound → algebraic_dependence_condition_2 → substitution_intermediate_valuation_condition → analytic_derivative_condition_7 → special_locus_height_condition → polynomial_method_condition

end AnalyticExtension.SubspaceDivisorData
