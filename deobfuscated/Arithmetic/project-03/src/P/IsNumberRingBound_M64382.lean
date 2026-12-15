import P.IntermediateFieldCondition_M07110
import P.Core_M26219
import P.DifferentialPointConfiguration_M63776

noncomputable section
namespace w_arith.IndependentTriple.four_term_bounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Height Module AbcStatement_1 V V.ArithmeticReduction V.EffectiveForm_1 V.EffectiveForm_1.Field V.EffectiveForm_1.FiniteIndexData
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)
variable (G : ℕ → ℕ)

def uniform_nat_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralPlanePresentation I →
    invariant_set_family_ideal_condition 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → invariant_family_polynomial_bounds g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ invariant_family_estimate_1 𝒜 I d e δ C r ρ

def projective_evaluation_sum_representation : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → projective_coset_condition g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (padic_matrix_set_transform p), graded_configuration_bound I c → witt_vector_family_condition 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_filtration_1 p _ _ 1 e ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] T Θ (v : WittCoordinateLift p Φ S),
          local_taylor_congruence.DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (padic_matrix_set_transform p) _ T (disjoint_average_norm_dist_bounds p (fun _ : Fin s => n) _ h) = ∑ i, ev (padic_matrix_set_transform p) _ T (A i) * q i

def finite_generation_condition : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), Sized_1 g X y c w → subgroup_growth_condition g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ProjectiveImageCriterion γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (wed_100 : ∀ f, v f ∈ A), projective_coset_condition (G g) 𝓜 ∧ Alg_102 (G g) y ϑ ∧ (∀ f, Alg_102 (G g) y (v f)) ∧
      projective_ideal_condition 𝓜 (ParametricPolynomialPresentation.witt_constraint_polynomials c) ∧ projective_ideal_condition_1 𝓜 (ParametricPolynomialPresentation.witt_constraint_polynomials c) ∧ local_taylor_congruence.DifferentialGenericPoint 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), graded_configuration_bound (ParametricPolynomialPresentation.witt_constraint_polynomials c) c' →
        local_taylor_congruence.DifferentialGenericPoint 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, wed_100 f⟩ = v' f

def bounded_subfield_configuration (X : FieldWithFinitelyGeneratedSubfield) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (padic_matrix_set_transform p),
    ∃ (m : ℕ) (R : Fin m → ψ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_filtration_1 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (padic_matrix_set_transform p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = padic_coordinate_eval (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def subfield_growth_condition : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), Sized_1 g X y c w → n + k + card ψ + card ζ ≤ g → subgroup_growth_condition g y S → subgroup_growth_condition g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ Alg_102 g y (β f) ∧ ∀ j, Alg_102 g y (z f j)) → 0 < n → bounded_subfield_configuration X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, subgroup_growth_condition (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : FieldValuedPoint X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ place_selection_height (fun f => x.val (β f)) a b → bounded_field_coordinates (G g₁) (r * J) fun i => x.val (X.T i)

def number_field_specialization_condition_8 : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      SeparatingFormFamily.witt_evaluation_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def subfield_approximation_condition : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : Pol_101 (padic_matrix_set_transform p) fun _ : η => n), R ∈ weight_filtration_1 p _ _ 1 k → ∃ R' : Pol_101 (padic_matrix_set_transform p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weight_filtration_1 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, padic_coordinate_eval ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (padic_matrix_set_transform p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def power_basis_coefficient_size_bound : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), Sized_1 g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → Alg_102 g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, Alg_102 g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, Alg_102 (G g) y (a j)

def linear_independence_under_specialization : Prop := ∀ (g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  Sized_1 g X y c w → card μ ≤ g → (∀ i, Alg_102 g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, Alg_102 (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, Alg_102 (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, subgroup_growth_condition (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : FieldValuedPoint L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def finite_generator_bound : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : FieldWithFinitelyGeneratedSubfield) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), Sized_1 g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → invariant_family_polynomial_bounds g 𝒜 →
    (∀ j, Alg_102 g y (c j)) → (∀ l, Alg_102 g (algebraMap X.K L ∘ y) (t l)) → Alg_102 g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.IsIntegralPlanePresentation I → invariant_family_ideal_condition 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → graded_configuration_bound I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => eval_polynomial_mv_polynomial c' t ϑ (𝒜.β f) / eval_nested_mv_polynomial c' t 𝒜.D
    eval_polynomial_mv_polynomial c' t ϑ 𝒜.W = 0 → eval_nested_mv_polynomial c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → AnalyticLocalSection X.K L d fun f i => eval_polynomial_mv_polynomial c' t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c' t 𝒜.D, (∀ j, (κ j).weighted_norm_mul_le β (n * k) ≠ 0) →
      (∀ j i, Alg_102 g y ((κ j).tower_1 i)) → ∃ k' ≤ G g, ∃ S 𝒢, subgroup_growth_condition (G g) y S ∧ subgroup_growth_condition (G g) y 𝒢 ∧
        bounded_subfield_configuration X S 𝒢 (fun j => (κ j).local_exponent_sum_sub_correction β (n * k) (n ^ 3 * k)) (fun j => (κ j).tower_1) n k'

def finite_place_height_discriminant_bound : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def subfield_separation_condition : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → AnalyticLocalSection E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).weighted_norm_mul_le β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower_1 i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower_1 i) ≤ 1) ∧
      place_selection_height β a b - M * Real.log |(discr F : ℝ)| - C' ≤ place_selection_height (fun j => (κ j).local_exponent_sum_sub_correction β N M) (fun _ => 0) b'

def subfield_complexity_bound_1 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def exists_smaller_etale_shadow : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : RationalShadowApproximation σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.Pol_100 g → S.EtaleSolution c t →
  (Exceptional_1 g (S.exists_embedding_transcendental_image c t) → ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (bounded_field_coordinates g r fun i : S.T => t i) → ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def is_number_ring_bound : Prop := ∀ G G', theta_locus_at 2 G G' → exists_smaller_etale_shadow G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : RationalShadowApproximation τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.Pol_100 g →
      S.EtaleSolution c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      Exceptional_1 (G g) (S.exists_embedding_transcendental_image c' y) ∨ bounded_field_coordinates (G g) (r * J) fun i : S.T => y i

def invariant_family_approximation_condition {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝒜.W = 0 → (∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (b w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (eval_polynomial_mv_polynomial c t ϑ (𝒜.z (a v) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ place_selection_height (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) a b →
      bounded_field_coordinates e (r * J) fun l => t (.inl l)

def ideal_specialization_condition_2 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, Bounded_1 g f) ∧ I = Ideal.span s

def number_field_reduction_1 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.IsIntegralPlanePresentation I →
    invariant_family_ideal_condition 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → invariant_family_polynomial_bounds g 𝒜 → ideal_specialization_condition_2 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ invariant_family_approximation_condition 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def intermediate_field_height_condition_10 : Prop := ∀ G G', Lift G G' → invariant_family_polynomial_condition G → place_selection_height_inequality G → number_field_polynomial_condition_88 G →
  number_field_polynomial_condition_26 G → quot_of_size_height_bound G → uniform_nat_predicate_condition G' (· = 1)
def intermediate_field_degree_condition_3 : Prop := ∀ G G', Lift G G' → witt_vector_adjoin_bound_of_teichmuller G → exists_bounded_small_polynomial G → bounded_invariant_family_reduction G →
  uniform_nat_predicate_condition G (· = 1) → uniform_nat_predicate_condition G' fun _ => True
def intermediate_field_extension_condition_1 : Prop := ∀ G G', Lift G G' → witt_vector_adjoin_bound_of_teichmuller G → number_field_polynomial_condition_14 G → weighted_derivative_expansion_condition G →
  projective_evaluation_sum_representation G'
def intermediate_field_generator_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → absolute_value_condition_37 G → finite_generation_condition G'
def intermediate_field_basis_condition_3 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → sized_number_field_absolute_value_condition G → finite_generation_condition G →
  projective_evaluation_sum_representation G → (uniform_nat_predicate_condition G fun _ => True) → subfield_growth_condition G'
def intermediate_field_embedding_condition_3 : Prop := ∀ G G', theta_locus_at 1 G G' → invariant_family_polynomial_hypothesis G → Pol_100.EquivariantRadialContraction G → number_field_bound_condition_5 G →
  number_field_specialization_condition_8 G' ∧ subfield_approximation_condition G' ∧ power_basis_coefficient_size_bound G' ∧ linear_independence_under_specialization G' ∧ finite_place_height_discriminant_bound G' ∧ subfield_separation_condition G' ∧
    subfield_complexity_bound_1 G' ∧ exists_smaller_etale_shadow G'
def intermediate_field_descent_condition_7 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → subfield_approximation_condition G → power_basis_coefficient_size_bound G →
  linear_independence_under_specialization G → finite_generator_bound G'
def intermediate_field_uniformity_condition_2 : Prop := is_number_ring_bound → ∀ G G', theta_locus_at 3 G G' → Pol_100.EquivariantRadialContraction G →
  V.EffectiveHeightBounds.HeightTransfer_1.alg_size_bound_of_polynomial_root G → local_absolute_value_condition_2 G → log_height_bound_of_nonvanishing G →
  sized_number_field_absolute_value_condition G → quot_of_size_height_bound G → subfield_growth_condition G → finite_generator_bound G → power_basis_coefficient_size_bound G →
  linear_independence_under_specialization G → subfield_separation_condition G → subfield_complexity_bound_1 G → StableLiftFamily G exists_smaller_etale_shadow → number_field_reduction_1 G' RootedValuationFamily
def intermediate_field_finiteness_condition : Prop := ∀ G G', Lift G G' → number_field_reduction_1 G RootedValuationFamily → number_field_reduction_1 G' fun _ _ _ => True

end w_arith.IndependentTriple.four_term_bounds
