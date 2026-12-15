module
public import P.NonarchimedeanPlaceBound_M37235

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace finite_place_bound_2
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def gram_form_eq_quadratic_of_sum (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def label_polynomial (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def rational_shadow_estimate (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (gram_form_eq_quadratic_of_sum ℓ)).toRingHom (label_polynomial t)

theorem linear_substitution_eval_1 {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (rational_shadow_estimate ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [rational_shadow_estimate, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (gram_form_eq_quadratic_of_sum ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [gram_form_eq_quadratic_of_sum]
    rw [← key]
    rfl
  · simp [label_polynomial]

def growth_index_bound (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def polynomial_index_count (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def max_101 (G : ℕ → ℕ) (g : ℕ) : ℕ := polynomial_index_count G g ^ g

def polynomial_complexity_bound_of_functions (G : ℕ → ℕ) (g : ℕ) : ℕ := G (max_101 G g * g + polynomial_index_count G g)

def genus_bound_of_growth (G : ℕ → ℕ) (g : ℕ) : ℕ := G (polynomial_complexity_bound_of_functions G g)

def degree_bound_of_growth (G : ℕ → ℕ) (g : ℕ) : ℕ := growth_index_bound G (genus_bound_of_growth G g)

def coset_polynomial_size (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((degree_bound_of_growth G g + 2) ^ (degree_bound_of_growth G g + 4))

end finite_place_bound_2
end Corollaries_1.LogCotangent_1
