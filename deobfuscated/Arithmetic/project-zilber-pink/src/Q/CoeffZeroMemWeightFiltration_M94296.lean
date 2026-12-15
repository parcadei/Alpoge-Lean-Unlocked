module
public import Mathlib

@[expose] public section

namespace MultivariatePolynomial_2
variable {σ R : Type*} [CommSemiring R]

theorem coeff_zero_mem_weight_filtration (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_congr_1 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end MultivariatePolynomial_2
