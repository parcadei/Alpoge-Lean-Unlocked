module
public import P.GeneratingPointData_M79251

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace subextension_degree_bound_2
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def word_linear_map (Φ : ω.GeneratingPointData o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem word_linear_map_nil (Φ : ω.GeneratingPointData o ξ) (g : K) : word_linear_map Φ [] g = g := rfl

theorem word_linear_map_cons (Φ : ω.GeneratingPointData o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    word_linear_map Φ (j :: w) g = Φ.D j (word_linear_map Φ w g) := rfl

def polynomial_coordinate_value {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end subextension_degree_bound_2
end Corollaries_1.LogCotangent_1
