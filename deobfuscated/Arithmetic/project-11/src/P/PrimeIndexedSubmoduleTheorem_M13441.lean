import P.MeasureBoundOfPrimeDecomposition_M57609
import P.LargeCharacteristicPolynomialBound_M81580

namespace w_arith.PrimeSumEstimates
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial)
open Ari_102.Pri_101.PolynomialElimination_2 (uniform_projective_property weight_filtration_submodule integer_witt_lift coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero weight_filtration)

theorem prime_indexed_submodule_theorem : polynomial_measure_hypothesis := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : ConstantTuple_1.dual_lattice_submodule p dep ((1 - e) * N) y K ≤
      (weighted_lattice_constraint p dep N ((1 - e) * N)
        (((K.map (perturb_constraint e)).map (G.map_weierstrass_point y')).map (indexed_presentation_estimate e))).comap
        (uniform_projective_property p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ExplicitBounds_1.ArithmeticGrowth.polynomial_atlas_condition_holds_1 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) (y' z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ weight_filtration p dep (preserves_product_and_polynomial p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end w_arith.PrimeSumEstimates
