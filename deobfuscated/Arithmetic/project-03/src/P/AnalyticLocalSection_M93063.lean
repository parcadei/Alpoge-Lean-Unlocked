import P.ConjugateFrameSections_M50403
import P.WeightedNormMulLe_M44174
import P.EvalWeightedHomogeneousScale_M41776
import P.NumberFieldCoordinateConditions_M62125

noncomputable section
namespace w_arith.IndependentTriple
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 V
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def invariant_family_ideal_condition {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (padic_matrix_set_transform p), graded_configuration_bound I c →
    ∃ (m : ℕ) (Q A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n) (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n)
      (h : MvPolynomial σ (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f (Q i) (R i f)

def invariant_family_coordinate_bound {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (b w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (a v) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b →
      bounded_field_coordinates e (r * J) fun l => t (.inl l)

def number_field_goodness_criterion (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → 𝒜.IsIntegralPlanePresentation I → invariant_family_ideal_condition 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, invariant_family_coordinate_bound 𝒜 I d e (n ^ 3 * k) δ C good

def RootedValuationFamily (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
def intermediate_field_condition_53 : Prop := Superelliptic_1.prime_power_window_dedekind_height_condition → number_field_goodness_criterion RootedValuationFamily → number_field_goodness_criterion fun _ _ _ => True

structure AnalyticLocalSection (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  local_ratio_and_ne_zero : IntermediateField.adjoin E {θ} = ⊤
  exists_derivation_test_family : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace AnalyticLocalSection
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : AnalyticLocalSection E F d z)
def weighted_norm_mul_le (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def abelian_height_galois_bound : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def local_exponent_sum_sub_correction (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.weighted_norm_mul_le β N) * Algebra.norm E κ.abelian_height_galois_bound ^ M)⁻¹
def tower_1 : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end AnalyticLocalSection

def number_field_uniformity_2 : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      SeparatingFormFamily.witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def uniform_filtered_coordinate_eval_lift : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : Pol_101 (padic_matrix_set_transform p) fun _ : η => n), R ∈ weight_filtration_1 p _ _ 1 k → ∃ R' : Pol_101 (padic_matrix_set_transform p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weight_filtration_1 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, padic_coordinate_eval ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (padic_matrix_set_transform p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
def field_generation_condition_12 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → SeparatingFormFamily.sum_mem_witt_submodule_of_const_base_change → number_field_uniformity_2 → uniform_filtered_coordinate_eval_lift

def primitive_element_subring_specialization : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y

def number_field_descent_1 : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : FieldValuedPoint L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)

def exists_nonvanishing_frame_polynomials : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → 𝒜.IsIntegralPlanePresentation I →
    invariant_family_ideal_condition 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → graded_configuration_bound I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => eval_polynomial_mv_polynomial c' t ϑ (𝒜.β f) / eval_nested_mv_polynomial c' t 𝒜.D
    eval_polynomial_mv_polynomial c' t ϑ 𝒜.W = 0 → eval_nested_mv_polynomial c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → AnalyticLocalSection X.K L d fun f i => eval_polynomial_mv_polynomial c' t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c' t 𝒜.D, (∀ j, (κ j).weighted_norm_mul_le β (n * k) ≠ 0) →
      ∃ k', field_vector_matrix_condition X (fun j => (κ j).local_exponent_sum_sub_correction β (n * k) (n ^ 3 * k)) (fun j => (κ j).tower_1) n k'
def relative_degree_condition_2 : Prop :=
  local_taylor_congruence.mv_polynomial_degree_condition_3 → SeparatingFormFamily.witt_splitting_of_separable_reduction → uniform_filtered_coordinate_eval_lift → primitive_element_subring_specialization → number_field_descent_1 → exists_nonvanishing_frame_polynomials

def embedding_approximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def number_field_approximation : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤

def AffineRatioCover : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → AnalyticLocalSection E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).weighted_norm_mul_le β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower_1 i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower_1 i) ≤ 1) ∧
      place_selection_height β a b - M * Real.log |(discr F : ℝ)| - C' ≤ place_selection_height (fun j => (κ j).local_exponent_sum_sub_correction β N M) (fun _ => 0) b'
def affine_ratio_cover_of_prime_independence : Prop := embedding_approximation → number_field_approximation → AffineRatioCover

def frame_polynomial_condition_1 : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def exists_scale_excluding_local_matrix_approximation : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (LocalMatrixApproximation : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, LocalMatrixApproximation ρ E J c y → LocalMatrixApproximation ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : FieldWithFinitelyGeneratedSubfield) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : FieldValuedPoint X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → LocalMatrixApproximation ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        bounded_field_coordinates e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ LocalMatrixApproximation ρ E J c y
def algebraic_extension_condition_6 : Prop :=
  number_field_arithmetic_condition_7 → has_negligible_height.field_valued_point_of_relations → has_negligible_height.algebraicity_under_specialization_off_zero → has_negligible_height.absolute_height_hypothesis → exists_scale_excluding_local_matrix_approximation

def field_descent_condition_3 : Prop := bounded_coordinates_of_place_selection_height → exists_nonvanishing_frame_polynomials → primitive_element_subring_specialization → AffineRatioCover → frame_polynomial_condition_1 → exists_scale_excluding_local_matrix_approximation →
  has_negligible_height.adjoin_specialization_height_bound → number_field_goodness_criterion RootedValuationFamily

end w_arith.IndependentTriple

