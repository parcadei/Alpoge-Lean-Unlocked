module
public import P.ValuationExtensionBound_M61112

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.local_taylor_congruence w_arith.V.ParametricPolynomialPresentation
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open w_arith.V.EffectiveHeightBounds (ChartedDeformationData)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

def exists_algebraically_independent_lift : Prop := section_frame_intermediate_field_condition → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : FieldValuedPoint K F), ChartedDeformationData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def arithmetic_polynomial_family_condition_1 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded_1 g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    bounded_field_coordinates g ((g + 1) * (1 + ∑ k, ht (c k))) t

def bounded_specialization_preserving_vanishing (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded_1 g θ → height_polynomial_bound g W →
  height_polynomial_bound g B → (∀ l, height_polynomial_bound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, Bounded_1 g (num f) ∧ Bounded_1 g (den f) ∧ eval_nested_mv_polynomial (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    eval_nested_mv_polynomial (algebraMap F K ∘ c) x (den f) ≠ 0) →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) W = 0 →
  nested_polynomial_relation (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) W →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) B * x l =
    eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      theta_value_entry_nonvanishing (G^[4] g) 𝓜 (witt_constraint_polynomials c) ∧ 𝓜.W = W ∧
      DifferentialGenericPoint 𝓜 (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), graded_configuration_bound (witt_constraint_polynomials c) c'' →
        DifferentialGenericPoint 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (eval_nested_mv_polynomial c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * eval_nested_mv_polynomial c'' (v' ∘ co) (den f) = eval_nested_mv_polynomial c'' (v' ∘ co) (num f)) ∧
          ∀ h, eval_nested_mv_polynomial (algebraMap F K ∘ c) x h = 0 → eval_nested_mv_polynomial c'' (v' ∘ co) h = 0

def growth_of_integral_polynomial_bound : Prop := intermediate_field_polynomial_condition_57 → field_elimination_condition → ∀ a G, is_monotone_majorant a G → integral_mv_polynomial_bound G → bounded_specialization_preserving_vanishing G

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
