module

public import P.PairedCoordinateValue_M45825

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def fiber_polynomial_bounds (eval_sum_elim_eq_algebra_map_mul : κ → ι) (f : κ → PolynomialListBounds L) (b : ι) : PolynomialListBounds L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), f k τ j

def coordinate_average (eval_sum_elim_eq_algebra_map_mul : κ → ι) (f : κ → PolynomialListBounds L) (q' : ℕ) [NeZero q'] (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun b => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) q' (SiegelGeometryCoreHypotheses b)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
