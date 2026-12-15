import P.PolynomialSizeBounds_M82975

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1

def shafarevich_finiteness_1 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm_1 F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def valuation_approximation_condition_3 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * tendsto_of_flat_valuation_transfer τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def valuation_restriction_condition_3 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : bounded_family_indices n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : finite_family_count_condition n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (bounded_family_indices n d) ℚ) (w : Fin p → MvPolynomial (bounded_family_indices n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (weighted_eval_linear x))).coeff α) = 0) →
  ∃ u : MvPolynomial (bounded_family_indices n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_family_indices n d → Ω,
      (∀ P : MvPolynomial (bounded_family_indices n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (weighted_eval_linear y) ∈ s

def valuation_bound_condition_3 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : bounded_family_indices n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (bounded_family_indices n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_family_indices n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → iterated_derivative_bound O (weighted_eval_linear y)) →
        (∀ P : MvPolynomial (bounded_family_indices n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (weighted_eval_linear y)) ∈ s

structure ValuationReductionLaws : Prop where
  polynomial_relation_eq : substitution_and_coefficient_derivation_laws → valuation_restriction_condition_3
  valuation_polynomial_eq : arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → PointSubgroupData → valuation_approximation_condition_3 → valuation_restriction_condition_3 → valuation_bound_condition_3
  quantitative_hypersurface_polynomial : substitution_and_coefficient_derivation_laws → valuation_bound_condition_3 → shafarevich_finiteness_1

theorem shafarevich_finiteness_of_specialization (l : ValuationReductionLaws) (e : arithmetic_action_intermediate_valuation) (s : substitution_and_coefficient_derivation_laws) (g : valuation_restriction_condition_88) (f : PointSubgroupData) (x : valuation_approximation_condition_3) :
    shafarevich_finiteness_1 := l.quantitative_hypersurface_polynomial s (l.valuation_polynomial_eq e s g f x (l.polynomial_relation_eq s))

end SmoothHypersurfaces_1
