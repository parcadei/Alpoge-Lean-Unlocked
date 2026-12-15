module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

def arithmetic_degree_condition : Prop := ∀ (k L F M : Type) [Field k] [Field L] [Algebra k L] [Field F] [Fintype M]
  [DecidableEq M] (D : M → Derivation k L L) (Ξ : M → Finset L) (z : FieldValuedPoint L F) (a : M → L), derivation_finset_family_compatibility D Ξ →
  (∀ i, a i ∈ Ξ i) → (∀ i, a i ∈ z.A ∧ (a i)⁻¹ ∈ z.A ∧ ∀ s, D s (a i) ∈ z.A) →
    (Matrix.of fun s i => z.val (D s (a i)) / z.val (a i)).det = ∏ i, z.val (D i (a i) / a i)

def mv_polynomial_height_condition_2 : Prop := ∀ (k F L Z M ν : Type) [Field k] [Field F] [NumberField F] [Field L] [Algebra k L]
  [Fintype M] [DecidableEq M] [Fintype ν] [DecidableEq ν] (D : M → Derivation k L L) (z : FieldValuedPoint L F)
  (𝒰 : Finset L) (co : L → ν) (S : Finset L) (Ξ : M → Finset L) (c : Z → F) (p : M ⊕ ν → F)
  (v : M → M ⊕ ν → F) (E : ℝ),
  (∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
    ∀ s, D s u ∈ z.A ∧ v s (.inr (co u)) = z.val (D s u)) →
  (∀ b ∈ S, z.val b ≠ 0 ∧ ∃ j, c j = z.val b) → derivation_finset_family_compatibility D Ξ → (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ D i u ∈ 𝒰) →
    projective_integrality_at c p v E → projective_point_field_condition D z S Ξ (E / finrank ℚ F)

def mv_polynomial_height_of_arithmetic_degree : Prop := arithmetic_degree_condition → mv_polynomial_height_condition_2

def arithmetic_height_condition_4 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (g : ℕ) (a : MvPolynomial σ ℤ)
  (x : σ → F), Bounded_1 g a → ht (MvPolynomial.aeval x a) ≤ g * (1 + ∑ s, ht (x s))

def mv_polynomial_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : DerivationEmbeddingFamily D (A ⊕ M)) (q : A → poi_100 F K) (Φ : φ → K)
  (𝒰 : Finset P.L) (S : Finset F), IntegralProjectiveFamily P₀ t y → D t = 1 → DegreeLe_1 P₀ g → height_1 P₀ ≤ H →
  Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, SubmoduleLimitModel F t y g H (Φ f)) →
  (∀ u ∈ 𝒰, u ≠ 0 ∧ Quo_100 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    ∃ (Z ν : Type) (_ : Fintype Z) (_ : Fintype ν) (_ : DecidableEq ν) (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
      (c : Z → F) (co : P.L → ν) (𝒲 : Finset (MvPolynomial (M × φ) F)) (B : Set (poi_100 F K)),
      Fintype.card (Z ⊕ M ⊕ ν) ≤ G g ∧ (∀ i, Bounded_1 (G g) (ρ i)) ∧ (∀ b ∈ S, ∃ j, c j = b) ∧
      ∑ j, ht (c j) ≤ G g * (1 + H) ∧ 𝒲.card ≤ G g ∧
      (∀ h ∈ 𝒲, h.totalDegree ≤ G g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) ∧
      B.encard ≤ G g ∧ (∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f, Φ f ∈ O.1) ∧ ∀ f ∈ O.1, D f ∈ O.1) ∧
      ∀ (x : M → poi_100 F K) (z : FieldValuedPoint P.L F), (∀ i, x i ∉ B) → CompatiblePointEvaluation P z (Sum.elim q x) →
        (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) h ≠ 0) →
        (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧ ∃ (p : M ⊕ ν → F) (v : M → M ⊕ ν → F), polynomial_direction_condition_2 ρ c p v ∧
          (∀ i, p (.inl i) = value_1 (x i) t) ∧
          (∀ u ∈ 𝒰, p (.inr (co u)) = z.val u ∧ ∀ s, v s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
          ∑ l, ht (p l) ≤ G g * (1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y)))

def mv_polynomial_degree_condition_1 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g N : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : DerivationEmbeddingFamily D (A ⊕ M)) (Φ : φ → K)
  (𝒲 : Finset (MvPolynomial (M × φ) F)) (R : MvPolynomial M F) (T : Set (poi_100 F K)), IntegralProjectiveFamily P₀ t y →
  DegreeLe_1 P₀ g → Fintype.card M + Fintype.card φ + 𝒲.card ≤ g → (∀ f, SubmoduleLimitModel F t y g H (Φ f)) →
  (∀ O ∈ T, t ∈ O.1 ∧ ∀ f, Φ f ∈ O.1) →
  (∀ h ∈ 𝒲, h.totalDegree ≤ g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) →
  R ≠ 0 → R.totalDegree ≤ N → G (g + N) < T.encard →
    ∃ x : M → poi_100 F K, (∀ i, x i ∈ T) ∧
      (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) h ≠ 0) ∧
      MvPolynomial.eval (fun i => value_1 (x i) t) R ≠ 0

def iterated_mv_polynomial_growth : Prop := ded_100 → iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → arithmetic_height_condition_4 →
  ∀ G, Num_100 G → chart_representation_and_extension_laws G → mv_polynomial_growth_condition G^[40]

def iterated_mv_polynomial_degree : Prop := ded_100 → iterate_and_jump_growth_laws → ∀ G, Num_100 G → chart_representation_and_extension_laws G → mv_polynomial_degree_condition_1 G^[40]

def number_field_polynomial_bound_104 : Prop := iterate_and_jump_growth_laws → arithmetic_degree_condition → mv_polynomial_height_of_arithmetic_degree → arithmetic_height_condition_4 → iterated_mv_polynomial_growth →
  iterated_mv_polynomial_degree → relative_integrality_condition

end Corollaries_1.Curves_1
