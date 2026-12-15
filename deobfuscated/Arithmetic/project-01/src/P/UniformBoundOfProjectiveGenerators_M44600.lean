import P.ExistsMultipleOfEigenvalueMem_M99354

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector.RecursiveMeasure
variable {n : ℕ}

theorem quadratic_form_nonneg {g : transform_compatible n} (h : g.PosSemidef) (w : E n) : 0 ≤ transformation_factor g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem quadratic_form_add_smul_1 (g g' : transform_compatible n) (ε : ℝ) (w : E n) : transformation_factor (g + (ε : ℂ) • g') w = transformation_factor g w + ε * transformation_factor g' w := by
  unfold transformation_factor
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem uniform_bound_of_projective_generators {Z : CompactChartedSpace n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end ProjectiveVarieties_1.centralizes_rational_vector.RecursiveMeasure
