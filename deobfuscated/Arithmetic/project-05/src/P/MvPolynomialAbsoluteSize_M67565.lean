module
public import P.SubstMemHomogeneousSubmodule_M13480

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

abbrev polynomial_bound_data_1 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def polynomial_bound_data_1.homogeneous_exponent {q N : ℕ} (μ : polynomial_bound_data_1 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def monomial_coeff_matrix {K : Type} [CommRing K] {q N : ℕ} (e : polynomial_bound_data_1 q N → MvPolynomial (Fin q) K) :
    Matrix (polynomial_bound_data_1 q N) (polynomial_bound_data_1 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.homogeneous_exponent

def mvp_100 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def coefficient_norm {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
