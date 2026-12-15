import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.MultivariatePolynomialMeasure

variable {N n R : ℕ}

def exists_embedding_tensor_retraction (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space_1 N) (X : ℂ → Space_1 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def eval_polynomial_matrix (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : Space_1 N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (exists_bounded_radical_certificate y : ℂ)) (c i j)

def polynomial_pairing_matrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → Space_1 N) (X : ℂ → Space_1 N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((exists_embedding_tensor_retraction σ L X z).conjTranspose * eval_polynomial_matrix c (X z) * exists_embedding_tensor_retraction σ L X z) a b

def frame_index_map (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space_1 N) (z : ℂ) (j : Fin n) : Space_1 N :=
  ∑ a, U z j a • B z a

end w_arith.Hyperbolic_1.MultivariatePolynomialMeasure
