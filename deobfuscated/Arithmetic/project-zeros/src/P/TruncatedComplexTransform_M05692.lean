module

public import P.WeightedNormMulLe_M04716
public import P.GaloisPrimeWeight_M29208

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DifferentiableMeasure_1

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def truncated_transform (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def place_interpolation_coeff (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def truncated_complex_transform (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, truncated_transform T (F (σ * τ)) z * truncated_transform T (F τ) (-z)

end ExtendedRiemannHypothesis_1.DifferentiableMeasure_1
