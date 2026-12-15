import P.ExistsUpdateColDetNeZero_M46826
import P.ParametricPolynomialData_M30371


section

noncomputable section

namespace ExplicitBounds_1.ParametricPolynomialPresentation

open MvPolynomial

def witt_constraint_polynomials {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def combined_variable_assignment {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def nested_polynomial_relation {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → eval_parameter_polynomial c x ϑ a = 0 → ∀ k, eval_sum_vars c x (a.coeff k) =
      0

def SectionDivisibilityRelations {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_sum_vars c (𝓜.optional_coordinate_values v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_sum_vars c (𝓜.optional_coordinate_values v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * eval_sum_vars c (𝓜.optional_coordinate_values v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def intermediate_field_polynomial_condition_57 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), vanishes_on_ideal (witt_constraint_polynomials c) c' →
      ∀ f, eval_sum_vars c x f = 0 → eval_sum_vars c' x' f = 0

def field_elimination_condition : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → nested_polynomial_relation c x ϑ W → eval_parameter_polynomial c x ϑ W = 0 →
    (∀ f, eval_sum_vars c x dl * v f = eval_parameter_polynomial c x ϑ (el f)) →
    (∀ f, eval_sum_vars c x f = 0 → eval_sum_vars c' x' f = 0) → IsUnit (eval_sum_vars c' x' dl)
        →
    eval_parameter_polynomial c' x' Θ W = 0 → (∀ f, eval_sum_vars c' x' dl * v' f = eval_parameter_polynomial c'
        x' Θ (el f)) →
    vanishes_on_ideal (witt_constraint_polynomials (combined_variable_assignment c x ϑ v)) (combined_variable_assignment c' x' Θ v')

def intermediate_field_polynomial_condition_48 : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    vanishes_on_ideal (witt_constraint_polynomials (combined_variable_assignment c T ϑ v)) (combined_variable_assignment c' T' Θ v') →
    SectionDivisibilityRelations 𝓜 e c T ϑ v → SectionDivisibilityRelations 𝓜 e c' T' Θ v'

def intermediate_field_polynomial_condition_60 : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem matrix_field_condition_holds : intermediate_field_polynomial_condition_60 := fun _ _ _ M N hM hN =>
  ExplicitBounds_1.IndexedCoordinateData.exists_perm_mixed_det_ne_zero M N hM hN

end ExplicitBounds_1.ParametricPolynomialPresentation
