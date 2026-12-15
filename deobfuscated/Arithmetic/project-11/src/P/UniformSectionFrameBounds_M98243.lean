import P.PairedIntegralsEqDiagonal_M38324

section

noncomputable section
namespace ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
open w_arith w_arith.V _root_.AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def section_frame_intermediate_field_condition : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : w_arith.V.FieldValuedPoint K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → polynomial_coordinate_family_condition T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : w_arith.V.FieldValuedPoint K' F),
      ChartedDeformationData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def subfield_descent_condition : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), polynomial_coordinate_family_condition T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ polynomial_coordinate_family_condition (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def UniformSectionFrameBounds (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.satisfies_presentation c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def intermediate_field_condition_121 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.Pol_100 g → card τ ≤ g → S.jacobian_level_condition g → UniformSectionFrameBounds X ω S c →
    ∃ (X' : AnalyticLocalSection) (ε : AnalyticLocalSection.GermEmbedding X X'), ε.germ_weight_compatibility ω ∧ X'.Pol_100 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.genus_height_bound_2 h J → (∀ t, ht (ω t) ≤ h * J) → X'.genus_height_bound_2 h J) ∧
      ∀ e r, X'.degree_radius_condition e r → Exceptional_1 e (S.presentation_assignment c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        tuple_height_bound_1 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def intermediate_extension_bound_2 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.jacobian_level_condition g → UniformSectionFrameBounds X ω S c →
    (Exceptional_1 g (S.presentation_assignment c (Sum.elim (X.z.val ∘ X.T) ω)) → X.degree_radius_condition g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.jacobian_level_condition (G g) ∧
          UniformSectionFrameBounds X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (tuple_height_bound_1 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.degree_radius_condition g r ∨
      ∃ (S' : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.jacobian_level_condition (G g) ∧
          UniformSectionFrameBounds X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def section_frame_card_descent : Prop := ∀ (X : AnalyticLocalSection) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.Pol_100 g → X.genus_height_bound_2 g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.jacobian_level_condition g →
  UniformSectionFrameBounds X ω S c → g ≤ g' → X.has_negligible_height (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.degree_radius_condition (G' g) (J / (g' + 1)) ∨ X.rational_weight_growth_condition G ω g (G' g) J ∨
      ∃ (S' : ArithmeticPolynomials.FinitePolynomialPresentation (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.jacobian_level_condition (G' g) ∧
          UniformSectionFrameBounds X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.exists_bounded_height_kernel_vector : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded_1 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.field_descent_hypothesis_1 : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, Bounded_1 g (ρ i)) → polynomial_coordinate_family_condition T (fun i => subst p (ρ i)) x →
    ∀ l, tuple_height_bound_1 (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_33 : Prop :=
  ∀ (X : AnalyticLocalSection) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.ArithmeticScaleConditions g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, Alg_102 g X.y (t k)) →
    tuple_height_bound_1 g r (X.z.val ∘ t) →
    tuple_height_bound_1 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def exists_section_with_wronskian_product_bounds : Prop := ∃ X : AnalyticLocalSection, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.Wro_100 G g J

def intermediate_field_condition_of_lift : Prop := absolute_height_condition_13 → section_frame_intermediate_field_condition → ArithmeticPolynomials.Field.coordinate_condition_of_specialization
    → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → intermediate_field_condition_121 G'
def arithmetic_subfield_condition_1 : Prop := subfield_descent_condition → ∀ G G', Lift G G' → w_arith.V.EffectiveForm_1.quot_of_size_height_bound G →
    intermediate_extension_bound_2 G'
def number_field_extension_property_1 : Prop := ∀ G G', theta_locus_at 1 G G' → intermediate_field_condition_121 G → intermediate_extension_bound_2 G → section_frame_card_descent G G'
def section_frame_number_field_adjoin_condition : Prop := ∀ G H G', theta_locus_at 1 H G' → section_frame_card_descent G H → w_arith.V.EffectiveHeightBounds.arithmetic_polynomial_condition G G'
def intermediate_number_field_condition : Prop := ∀ G G', Lift G G' → w_arith.V.EffectiveForm_1.quot_of_size_height_bound G →
  w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.exists_bounded_height_kernel_vector G'
def intermediate_number_field_generator_bound : Prop := ∀ G G', Lift G G' → w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.exists_bounded_height_kernel_vector G →
  w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.field_descent_hypothesis_1 G'
def algebraic_bound_lifting : Prop := w_arith.V.FieldExtensionData.valuation_compatibility_with_absolute_values → LocalArithmetic_1.directional_derivative_nonneg_criterion.arithmetic_field_extension_condition →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.field_descent_hypothesis_1 G →
    w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_33 G'

end ExplicitBounds_1.MultivariateArithmetic.exponential_integrability_inequality
