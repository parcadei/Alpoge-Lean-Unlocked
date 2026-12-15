module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

def polynomial_support_condition_29 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, Alg_102 g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def polynomial_degree_condition_136 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def Sub_100 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.Inv_100 g y' → Alg_102 g E.y x → Alg_102 (G g) y' x

def bounded_common_denominator : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.Inv_100 g w → E.Inv_100 g e → Fintype.card μ ≤ g →
  (∀ m, Alg_102 g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), Bounded_1 (G g) Q ∧ (∀ m k, Bounded_1 (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def integral_matrix_condition_2 : Prop := ∀ G, pol_104 G → Sub_100 fun g => G (g + 1)

def polynomial_derivation_condition_4 : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → ∀ G, Num_100 G → bounded_intermediate_field_span_coefficients G → Quot G → bounded_common_denominator G^[4]

def hypersurface_derivation_condition : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → polynomial_support_condition_29 → polynomial_degree_condition_136 → ∀ G, Num_100 G →
  Sub_100 (fun g => G (g + 1)) → bounded_common_denominator G^[4] → is_adapted_family G → linear_system_solution_quot_size_bound G → Span G^[10]

def polynomial_relation_condition_124 : Prop := iterate_and_jump_growth_laws → bombieri_lang_height_conjecture_1 → polynomial_support_condition_29 → polynomial_degree_condition_136 → integral_matrix_condition_2 →
  polynomial_derivation_condition_4 → hypersurface_derivation_condition → multivariate_polynomial_condition_11

end w_arith.V.EffectiveForm_1.Pol_100
