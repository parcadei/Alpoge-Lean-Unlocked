import P.IterateValueDerivativeIdentity_M00387

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private theorem fold_polynomial_values (M : ProjectiveImageCriterion K δ Λ) (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (y : Ω)
    (hM : M.DifferentialCoordinateSystem ι IterateGrowthBounds y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y
        (.C M.R) * IterateGrowthBounds.d u +
        (p.2 : Ω) * IterateGrowthBounds.d (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.R)) * u)
        (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y A / value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y
            (.C M.Δ) ^ (k + 1)) =
      value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (transform_bivariate_polynomial_1 M l A k) /
        value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [transform_bivariate_polynomial_1]
  | cons p l ih =>
    rw [List.foldl_cons, iterate_value_derivative_identity M ι IterateGrowthBounds y hM, ih]
    simp only [transform_bivariate_polynomial_1, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem iterate_value_algebra_compatibility (M : ProjectiveImageCriterion K δ Λ) (ι : K →+* Alg_100) (IterateGrowthBounds : FixedPairDecomposition Ω) (y : Ω)
    (hM : M.DifferentialCoordinateSystem ι IterateGrowthBounds y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    IterateGrowthBounds.map_coefficients_of_algebra_compatibility (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.R)) N m
        (value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y A / value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y
            (.C M.Δ)) =
      value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (projective_polynomial_transform M N m A) /
        value_1 ((algebraMap Alg_100 Ω).comp ι) IterateGrowthBounds.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := fold_polynomial_values M ι IterateGrowthBounds y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end ExplicitBounds_1.NumberFieldPlaces_1
