module
public import P.CommonFormallyEtaleHypersurfaceChart_M67441

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def witt_constraint_polynomials {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def combined_variable_assignment {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def nested_polynomial_relation {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → eval_polynomial_mv_polynomial c x ϑ a = 0 → ∀ k, eval_nested_mv_polynomial c x (a.coeff k) = 0

def SectionDivisibilityRelations {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * eval_polynomial_mv_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_nested_mv_polynomial c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * eval_nested_mv_polynomial c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def intermediate_field_polynomial_condition_38 : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def field_polynomial_condition_10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ eval_polynomial_mv_polynomial c x ϑ W = 0 ∧
      eval_polynomial_mv_polynomial c x ϑ (Polynomial.derivative W) ≠ 0 ∧ nested_polynomial_relation c x ϑ W ∧
      ∀ y : K, ∃ q a, eval_nested_mv_polynomial c x q ≠ 0 ∧ eval_nested_mv_polynomial c x q * y = eval_polynomial_mv_polynomial c x ϑ a

def intermediate_field_polynomial_condition_57 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    graded_configuration_bound (witt_constraint_polynomials c) c' → ∀ f, eval_nested_mv_polynomial c x f = 0 → eval_nested_mv_polynomial c' x' f = 0

def field_elimination_condition : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → nested_polynomial_relation c x ϑ W →
  eval_polynomial_mv_polynomial c x ϑ W = 0 → (∀ f, eval_nested_mv_polynomial c x dl * v f = eval_polynomial_mv_polynomial c x ϑ (el f)) →
  (∀ f, eval_nested_mv_polynomial c x f = 0 → eval_nested_mv_polynomial c' x' f = 0) → IsUnit (eval_nested_mv_polynomial c' x' dl) → eval_polynomial_mv_polynomial c' x' Θ W = 0 →
  (∀ f, eval_nested_mv_polynomial c' x' dl * v' f = eval_polynomial_mv_polynomial c' x' Θ (el f)) →
    graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c x ϑ v)) (combined_variable_assignment c' x' Θ v')

def intermediate_field_polynomial_condition_48 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  graded_configuration_bound (witt_constraint_polynomials (combined_variable_assignment c T ϑ v)) (combined_variable_assignment c' T' Θ v') → SectionDivisibilityRelations 𝓜 e c T ϑ v →
    SectionDivisibilityRelations 𝓜 e c' T' Θ v'

def field_polynomial_relation_condition : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def intermediate_field_substitution_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, eval_nested_mv_polynomial c x P' = q * aeval x P ∧ ∀ i, eval_nested_mv_polynomial c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def fraction_field_image_integral_growth_condition : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    der_108 X.D η ≠ 0 → der_108 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) P = 0 ∧
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      der_108 X.D η' * η' i₀ * eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(der_108 X.D η * η i₀ * eval_nested_mv_polynomial c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def intermediate_field_polynomial_condition_60 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def FilteredUnitFamily : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, der_108 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ der_108 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, der_108 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def exponent_growth_condition : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, der_108 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ProjectiveImageCriterion γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), projective_ideal_condition 𝓜 (witt_constraint_polynomials c) ∧ projective_ideal_condition_1 𝓜 (witt_constraint_polynomials c) ∧
        eval_nested_mv_polynomial c X.T 𝓜.dl ≠ 0 ∧ eval_polynomial_mv_polynomial c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, eval_nested_mv_polynomial c X.T 𝓜.dl * v f = eval_polynomial_mv_polynomial c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.normalized_coordinate_ratio β') * der_108 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def uniform_intermediate_field_condition_2 : Prop := field_polynomial_relation_condition → intermediate_field_substitution_condition → fraction_field_image_integral_growth_condition

def filtered_unit_family_of_integral_growth : Prop := intermediate_field_polynomial_condition_60 → FilteredUnitFamily

def is_defined_over_subfield : Prop := intermediate_field_polynomial_condition_38 → field_polynomial_condition_10 → intermediate_field_polynomial_condition_57 → field_elimination_condition →
  intermediate_field_polynomial_condition_48 → fraction_field_image_integral_growth_condition → FilteredUnitFamily → exponent_growth_condition

def intermediate_field_relation_condition : Prop := exponent_growth_condition → finite_index_of_admissible_degrees

theorem subfield_model_criterion (finite : intermediate_field_polynomial_condition_38) (generator : field_polynomial_condition_10) (free : intermediate_field_polynomial_condition_57)
    (cover : field_elimination_condition) (identities : intermediate_field_polynomial_condition_48) (separable : field_polynomial_relation_condition)
    (integral : intermediate_field_substitution_condition) (indexed_block_matrix : intermediate_field_polynomial_condition_60) (exchange : uniform_intermediate_field_condition_2) (tree : filtered_unit_family_of_integral_growth)
    (model : is_defined_over_subfield) (gate : intermediate_field_relation_condition) : finite_index_of_admissible_degrees :=
  gate (model finite generator free cover identities (exchange separable integral) (tree indexed_block_matrix))

end w_arith.V.ParametricPolynomialPresentation
