import Mathlib

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def conjugate_dual_list_criterion (x y : mixedSpace K) : ℝ :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

noncomputable def pow_dvd_of_mem_sup_span (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) : ℂ :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ))

noncomputable def mixed_space_transform (g : mixedSpace K → ℂ) (b : mixedSpace K) : ℂ :=
  ∫ z, g z * exp (-((2 * Real.pi * conjugate_dual_list_criterion K z b : ℝ) : ℂ) * I)

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
