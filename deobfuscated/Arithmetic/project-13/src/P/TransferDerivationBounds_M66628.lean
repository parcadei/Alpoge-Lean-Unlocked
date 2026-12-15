import Mathlib

section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm_1 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finite_place_vector_value (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight_1 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x

def affineHeight_1 (x : Fin n → K) : ℝ := Real.log (relativeLogHeight_1 x) / (Module.finrank ℚ K : ℝ)

def formHeight_1 (l : Fin n → K) : ℝ := affineHeight_1 (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight_1 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight_1 (L r)

def finite_place_finset_weight (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def transfer_derivation_bounds {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight_1 L + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)

end w_arith.Roth_1.Subspace_1
