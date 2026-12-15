module
public import P.WeightedLatticeBasis_M06334
public import P.MultigradedRadiusFiltration_M87428

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField

def constant_of_mem_all_valuation_subrings : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], RegularFunctionField k K →
  ∀ x : K, (∀ O : ValuationSubring K, valuation_subring_condition_1 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def mem_iff_integral_over_adjoin : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ valuation_neighborhood_1 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def valuation_descent_condition_1 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], RegularFunctionField k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def valuation_extension_condition_153 : Prop := valuation_descent_condition_1 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  RegularFunctionField k K → 2 ≤ prime_matrix_condition_of_siegel_geometry k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), is_regular_differential_1 k K s₁ ∧ is_regular_differential_1 k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def intermediate_valuation_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], RegularFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ valuation_neighborhood_1 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def intermediate_valuation_extension_condition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], RegularFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ valuation_parameter_set k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def exists_adapted_basis : Prop := series_determinant_degree_bound → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  RegularFunctionField k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ valuation_neighborhood_1 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ valuation_parameter_set k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), WeightedLatticeBasis k K t ω d

def intermediate_field_valuation_restriction : Prop := constant_of_mem_all_valuation_subrings → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  RegularFunctionField k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    WeightedLatticeBasis k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), NormalizedWeightedFamily k K t ω' d' l₀

end w_arith.tower_pairing_criterion
