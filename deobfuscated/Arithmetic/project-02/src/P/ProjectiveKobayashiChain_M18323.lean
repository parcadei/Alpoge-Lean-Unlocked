import P.ExistsNormalizedGenericPoint_M13018

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1

variable {N : ℕ}

inductive ProjectiveKobayashiChain (S : Set (Space_1 N)) : ℝ → Space_1 N → Space_1 N → Prop
  | refl (p : Space_1 N) (c : ℂ) : c ≠ 0 → ProjectiveKobayashiChain S 0 p (c • p)
  | step (L : ℝ) (p : Space_1 N) (X : ℂ → Space_1 N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → ProjectiveKobayashiChain S L p (X 0) →
        ProjectiveKobayashiChain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def height_exceptional_set_condition (S Δ : Set (Space_1 N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, ProjectiveKobayashiChain S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def local_curve_derivative_bound_on_cone : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (Space_1 M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  bounded_height_set S → height_exceptional_set_condition S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.homogeneous_system_of_integral_extension, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.homogeneous_system_of_integral_extension, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.analytic_growth_at_point x D

def bombieri_lang_height_bound_of_prime_family : Prop := PrimeFamilyEstimates → analytic_section_differentiability_condition → local_curve_derivative_bound_on_cone

end w_arith.Hyperbolic_1
