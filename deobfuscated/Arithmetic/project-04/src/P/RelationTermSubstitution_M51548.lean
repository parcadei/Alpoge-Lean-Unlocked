module
public import P.UniformSectionFrameBounds_M55377
public import P.ShadowVariableSupport_M66704

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open Fintype (card)

open Classical in
def extended_variable_polynomial_1 (X : AnalyticLocalSection) {τ : Type} (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def relation_term_substitution (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def combined_section_coordinates (X : AnalyticLocalSection) {τ : Type} (S : RationalShadowApproximation (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def shadow_coordinates_1 {σ τ : Type} (S : RationalShadowApproximation σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def shadow_coordinates (X : AnalyticLocalSection) {τ : Type} (S : RationalShadowApproximation (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def extended_coordinate_assignment (X : AnalyticLocalSection) {τ : Type} (S : RationalShadowApproximation (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (shadow_coordinates_1 S x') (shadow_coordinates X S x')

def coordinate_condition_of_etale_substitution : Prop := ∀ (X : AnalyticLocalSection) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.EtaleSolution c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    polynomial_coordinate_family_condition (relation_term_substitution X S a) (fun i => subst (X.z.val ∘ X.y) (extended_variable_polynomial_1 X S a i)) (Sum.elim c ω)

def number_field_extension_condition_137 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ), X.Pol_100 g → Subfield.closure (X.z.A : Set X.K) = ⊤

def intermediate_field_degree_condition_27 : Prop := Field.coordinate_condition_of_specialization → ∀ (G : ℕ → ℕ), Pol_100.IsIntegralPlanePresentation G → ∀ (X : AnalyticLocalSection) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : FieldValuedPoint K' ℚ), X.s + card τ ≤ 2 * g → S.Pol_100 g →
  S.EtaleSolution c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ relation_term_substitution X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extended_variable_polynomial_1 X S a i) = 0) →
    (∀ j, Alg_102 (G (3 * g)) (shadow_coordinates_1 S x') (x' (.inl j))) ∧ ∀ l, Alg_102 (G (3 * g)) (extended_coordinate_assignment X S x') (x' l)

def arithmetic_extension_condition : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (τ : Type) [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.Pol_100 g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ relation_term_substitution X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extended_variable_polynomial_1 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : relation_term_substitution X S a => x' t) → AlgebraicIndependent ℚ (extended_coordinate_assignment X S x')

def section_values_algebraic_over_generators : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ), X.Pol_100 g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def derivation_zero_on_generators_1 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def alg_of_size_map : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    Alg_102 g y x → Alg_102 g' y' (φ x)

def intermediate_number_field_condition_4 : Prop := Field.FieldWithFinitelyGeneratedSubfield.polynomial_system_condition_24 → arithmetic_extension_condition → section_values_algebraic_over_generators →
  alg_of_size_map → ∀ (X : AnalyticLocalSection) (g e : ℕ) (τ : Type) [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.Pol_100 g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ relation_term_substitution X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extended_variable_polynomial_1 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : relation_term_substitution X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, Alg_102 e (shadow_coordinates_1 S x') (x' (.inl j))) → (∀ l, Alg_102 e (extended_coordinate_assignment X S x') (x' l)) →
    IsTranscendenceBasis (gen (combined_section_coordinates X S x')) (shadow_coordinates X S x')

def extension_tower_condition : Prop := number_field_arithmetic_condition_7 → arithmetic_extension_condition → derivation_zero_on_generators_1 → alg_of_size_map → ∀ (X : AnalyticLocalSection)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : RationalShadowApproximation (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : FieldValuedPoint K' ℚ), X.Pol_100 g →
  card τ ≤ g → S.Pol_100 g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  ChartedDeformationData z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ relation_term_substitution X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extended_variable_polynomial_1 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : relation_term_substitution X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, Alg_102 e (extended_coordinate_assignment X S x') (x' l)) → IsTranscendenceBasis (gen (combined_section_coordinates X S x')) (shadow_coordinates X S x') →
    ∃ (X' : AnalyticLocalSection) (ε : AnalyticLocalSection.GermEmbedding X X'), ε.germ_weight_compatibility ω ∧ X'.Pol_100 e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.genus_height_bound_2 h J → (∀ t, ht (ω t) ≤ h * J) → X'.genus_height_bound_2 h J) ∧
      ∀ e' r, X'.degree_radius_condition e' r → Exceptional_1 e' (S.exists_embedding_transcendental_image c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        bounded_field_coordinates e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
