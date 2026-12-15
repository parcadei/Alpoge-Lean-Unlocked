import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

noncomputable def real_place_product (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) : ℂ :=
  ∏ v ∈ A, complex_phase_2 (embedding_of_isReal v.2 x)

noncomputable def real_place_factor_3 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

noncomputable def weighted_dirichlet_series (S : Set K) (W : K → ℂ) (s : ℂ) : ℂ :=
  ∑' x : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

def curve_integrality_corollary (S : Set K) : Set K :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

noncomputable def weighted_lattice_coset_sum (Λ M : AddSubgroup K) (w : K → ℂ) (b : K) : ℂ :=
  (Nat.card (Λ ⧸ M.addSubgroupOf Λ) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

noncomputable def exists_aeval_compatible_specialization (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) : ℂ :=
  ∑' a : S, w a * (∏ v ∈ A, ((embedding_of_isReal v.2 (a : K) : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v (a : K) ^ 2 : ℝ) : ℂ))

end graded_family_bound_2

end Deduction_1
