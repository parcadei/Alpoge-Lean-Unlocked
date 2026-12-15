module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1 MvPolynomial

structure Fra_100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  section_derivative_matrix_ne_zero : ∀ β, P.der_117 (u β) ≠ 0

attribute [instance] Fra_100.fintype

def eval_weighted_homogeneous_scale (P : Pair) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def polynomial_congruence_mod_ideal {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def ideal_elimination_condition {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), polynomial_congruence_mod_ideal I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def Dominates_1 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace Fra_100
variable {P : Pair} (𝒰 : Fra_100 P)

abbrev sta_100 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.sta_100 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.der_117 (𝒰.u β))

def coset_condition_genus (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * eval_weighted_homogeneous_scale P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    adelic_height (fun β => z.val (P.der_117 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def standard_monomial_relation_1 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : FieldValuedPoint P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * eval_weighted_homogeneous_scale P z) →
      polynomial_congruence_mod_ideal I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.coset_condition_genus ε ρ z

def absolute_value_distribution_condition (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ),
    ideal_elimination_condition I h s → 𝒰.standard_monomial_relation_1 𝒟 ε I h
end Fra_100

def adjoin_specialization_height_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def log_height_coord_le_of_first_eq_one : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def height_approximation_condition_1 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), adelic_height j u a b ≤ ∑ β, logHeight₁ (j β)

def weighted_eval_absolute_value_condition : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', adelic_height j u a b ≤ adelic_height j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def field_valued_point_of_relations : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : FieldValuedPoint K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def algebraicity_under_specialization_off_zero : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def absolute_height_hypothesis : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def field_presentation_exists : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → Dominates_1 I e →
    ∃ (X : FieldWithFinitelyGeneratedSubfield) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def admissible_degree_set (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : FieldWithFinitelyGeneratedSubfield) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : FieldValuedPoint P.K F) (z : FieldValuedPoint X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * eval_weighted_homogeneous_scale P z₀) → 𝒰.coset_condition_genus ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * eval_weighted_homogeneous_scale P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def absolute_value_degree_condition (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.absolute_value_distribution_condition 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ), I.IsPrime → Dominates_1 I 𝒰.gen → h ∉ I → ideal_elimination_condition I h (s + 1) →
      ∃ h' ∉ I, 𝒰.standard_monomial_relation_1 𝒟 ε I h'

def uniform_degree_set_bound (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Fra_100 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.absolute_value_distribution_condition 𝒟 ε s

def weighted_eval_absolute_value_extension_condition : Prop := number_field_arithmetic_condition_7 → field_presentation_exists

def admissible_degree_set_of_finite_index : Prop := adjoin_specialization_height_bound → log_height_coord_le_of_first_eq_one → weighted_eval_absolute_value_condition → InjectiveCommutingContraction →
  ∀ 𝒟, FiniteIndexData 𝒟 → admissible_degree_set 𝒟

def absolute_value_degree_of_admissible_degrees : Prop := field_valued_point_of_relations → algebraicity_under_specialization_off_zero → absolute_height_hypothesis → field_presentation_exists →
  ∀ 𝒟, admissible_degree_set 𝒟 → absolute_value_degree_condition 𝒟

def uniform_degree_bound_of_absolute_value_degree : Prop := ∀ 𝒟, absolute_value_degree_condition 𝒟 → uniform_degree_set_bound 𝒟

def linear_admissible_error_bound : Prop := adjoin_specialization_height_bound → log_height_coord_le_of_first_eq_one → height_approximation_condition_1 →
  ∀ 𝒟, uniform_degree_set_bound 𝒟 → admissible_error_bound 𝒟 fun C L => C * (1 + L)

theorem absolute_value_bound_of_partial_bounds (exists_bounded_rational_representation : adjoin_specialization_height_bound) (coordinate : log_height_coord_le_of_first_eq_one) (le : height_approximation_condition_1)
    (compare : weighted_eval_absolute_value_condition) (point : field_valued_point_of_relations) (is_algebraic_of_is_integral_adjoin : algebraicity_under_specialization_off_zero)
    (exchange : absolute_height_hypothesis) (tangent_finrank_eq_trdeg_of_adjoin_eq_top : weighted_eval_absolute_value_extension_condition) (relation : admissible_degree_set_of_finite_index)
    (part : absolute_value_degree_of_admissible_degrees) (all : uniform_degree_bound_of_absolute_value_degree) (final : linear_admissible_error_bound) : number_field_height_bound_condition :=
  fun dual contraction 𝒟 gate => final exists_bounded_rational_representation coordinate le 𝒟 (all 𝒟
    (part point is_algebraic_of_is_integral_adjoin exchange (tangent_finrank_eq_trdeg_of_adjoin_eq_top dual) 𝒟 (relation exists_bounded_rational_representation coordinate compare contraction 𝒟 gate)))

end w_arith.V.has_negligible_height
