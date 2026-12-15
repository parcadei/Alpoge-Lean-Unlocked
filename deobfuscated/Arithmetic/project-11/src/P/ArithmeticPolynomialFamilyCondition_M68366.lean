import P.ValuationExtensionBound_M73091

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial NumberField _root_.AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
  ExplicitBounds_1.ParametricPolynomialPresentation
open Fintype (card)

def exists_algebraically_independent_lift : Prop := MultivariateArithmetic.exponential_integrability_inequality.section_frame_intermediate_field_condition →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : w_arith.V.FieldValuedPoint K F),
        MultivariateArithmetic.ChartedDeformationData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      polynomial_coordinate_family_condition (Finset.univ.map e)
          (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def arithmetic_polynomial_family_condition_1 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded_1 g q → MultivariateArithmetic.exponential_integrability_inequality.subst c q ≠
      0 →
    aeval t (MultivariateArithmetic.exponential_integrability_inequality.subst c q) = 0 → tuple_height_bound_1 g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def bounded_specialization_preserving_vanishing (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded_1 g θ →
      height_polynomial_bound g W →
  height_polynomial_bound g B → (∀ l, height_polynomial_bound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded_1 g (num f) ∧ Bounded_1 g (den f) ∧ eval_sum_vars (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    eval_sum_vars (algebraMap F K ∘ c) x (den f) ≠ 0) →
  eval_parameter_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K ∘ c) x θ) W = 0 →
  ExplicitBounds_1.ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K ∘ c) x θ) W
      →
  eval_parameter_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, eval_parameter_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K ∘ c) x θ) B
      * x l =
    eval_parameter_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      theta_value_entry_nonvanishing (G^[4] g) 𝓜 (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) ∧ 𝓜.W = W ∧
      PolynomialDifferential_3.satisfies_presentation_1 𝓜 (algebraMap F K ∘ c) (x ∘ e) (eval_sum_vars (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        vanishes_on_ideal (ExplicitBounds_1.ParametricPolynomialPresentation.witt_constraint_polynomials c) c'' → PolynomialDifferential_3.satisfies_presentation_1 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (eval_sum_vars c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * eval_sum_vars c'' (v' ∘ co) (den f) = eval_sum_vars c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, eval_sum_vars (algebraMap F K ∘ c) x h = 0 → eval_sum_vars c'' (v' ∘ co) h = 0

def growth_of_integral_polynomial_bound : Prop := ExplicitBounds_1.ParametricPolynomialPresentation.intermediate_field_polynomial_condition_57 → ExplicitBounds_1.ParametricPolynomialPresentation.field_elimination_condition → ∀ a
    G, is_monotone_majorant a G →
    integral_mv_polynomial_bound G → bounded_specialization_preserving_vanishing G

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
