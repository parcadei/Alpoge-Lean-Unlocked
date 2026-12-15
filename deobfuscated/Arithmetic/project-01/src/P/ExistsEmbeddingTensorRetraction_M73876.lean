import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsEmbeddingTensorRetraction_M89577

noncomputable section

namespace w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials

open w_arith.Hyperbolic_1.MultivariatePolynomialMeasure

variable {N n R P : ℕ}

def exists_embedding_tensor_retraction (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space_1 P) (X : ℂ → Space_1 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def polynomial_pairing_matrix (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space_1 P) (X : ℂ → Space_1 N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((exists_embedding_tensor_retraction value L X z).conjTranspose * eval_polynomial_matrix h (X z) * exists_embedding_tensor_retraction value L X z) a b

def transform_section_component (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space_1 R) (z : ℂ) (j : Fin n) : Space_1 R :=
  ∑ a, U z j a • c z a

end w_arith.Hyperbolic_1.Log_1.HyperbolicPolynomials
